// Copyright 2025 Jonas Forsman
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// https://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.

// Project name: neorusticus
// Filename: ast.rs
// Creator: Jonas Forsman

//! Abstract Syntax Tree types for Prolog terms and clauses
//!
//! This module defines the core data structures that represent Prolog programs
//! after parsing: terms, clauses, and their associated operations.

use std::fmt;
use std::rc::Rc;
use std::hash::{Hash, Hasher};
use std::borrow::Borrow;

/// Reference-counted string for O(1) cloning.
/// Used for atom names, variable names, and functor names in Term.
#[derive(Clone, Eq)]
pub struct PStr(Rc<str>);

impl PStr {
    #[inline]
    pub fn as_str(&self) -> &str { &self.0 }
}

impl PartialEq for PStr {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        // Pointer equality first (fast path for Rc clones of the same string)
        Rc::ptr_eq(&self.0, &other.0) || self.0 == other.0
    }
}

impl PartialEq<str> for PStr {
    #[inline]
    fn eq(&self, other: &str) -> bool { self.0.as_ref() == other }
}

impl PartialEq<&str> for PStr {
    #[inline]
    fn eq(&self, other: &&str) -> bool { self.0.as_ref() == *other }
}

impl Hash for PStr {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl Borrow<str> for PStr {
    fn borrow(&self) -> &str { &self.0 }
}

impl AsRef<str> for PStr {
    fn as_ref(&self) -> &str { &self.0 }
}

impl std::ops::Deref for PStr {
    type Target = str;
    fn deref(&self) -> &str { &self.0 }
}

impl fmt::Debug for PStr {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "{}", self.0) }
}

impl fmt::Display for PStr {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "{}", self.0) }
}

impl From<&str> for PStr {
    #[inline]
    fn from(s: &str) -> Self { PStr(Rc::from(s)) }
}

impl From<String> for PStr {
    #[inline]
    fn from(s: String) -> Self { PStr(Rc::from(s.as_str())) }
}

impl PartialOrd for PStr {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for PStr {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.cmp(&other.0)
    }
}

/// Core Prolog term representation
///
/// All string fields use PStr (Rc<str>) for O(1) cloning.
/// Compound args use Rc<Vec<Term>> for O(1) cloning.
#[derive(Debug, Clone, PartialEq)]
pub enum Term {
    /// An atom: a constant identifier like `foo` or `hello`
    Atom(PStr),

    /// A variable: an identifier that can be unified with other terms
    Variable(PStr),

    /// A compound term: functor with arguments like `foo(bar, X)`
    Compound(PStr, Rc<Vec<Term>>),

    /// A numeric literal: integer values
    Number(i64),
}

impl Term {
    /// Convenience constructor for compound terms that wraps args in Rc.
    pub fn compound(functor: impl Into<PStr>, args: Vec<Term>) -> Self {
        Term::Compound(functor.into(), Rc::new(args))
    }

    /// Convenience constructor for atoms.
    pub fn atom(name: impl Into<PStr>) -> Self {
        Term::Atom(name.into())
    }

    /// Convenience constructor for variables.
    pub fn var(name: impl Into<PStr>) -> Self {
        Term::Variable(name.into())
    }

    /// Get the functor name and arity of a term
    ///
    /// # Returns
    /// - `Some((functor, arity))` for atoms (arity 0) and compound terms
    /// - `None` for variables and numbers
    ///
    /// # Examples
    /// ```
    /// use neorusticus::ast::Term;
    ///
    /// let term = Term::compound("foo", vec![Term::atom("bar")]);
    /// assert_eq!(term.functor_arity(), Some(("foo", 1)));
    ///
    /// let atom = Term::atom("hello");
    /// assert_eq!(atom.functor_arity(), Some(("hello", 0)));
    /// ```
    pub fn functor_arity(&self) -> Option<(&str, usize)> {
        match self {
            Term::Atom(name) => Some((name, 0)),
            Term::Compound(functor, args) => Some((functor, args.len())),
            _ => None,
        }
    }

    pub fn is_variable(&self) -> bool {
        matches!(self, Term::Variable(_))
    }

    pub fn is_atom(&self) -> bool {
        matches!(self, Term::Atom(_))
    }

    pub fn is_number(&self) -> bool {
        matches!(self, Term::Number(_))
    }

    pub fn is_compound(&self) -> bool {
        matches!(self, Term::Compound(_, _))
    }

    /// Get all variables in this term
    pub fn variables(&self) -> Vec<&PStr> {
        let mut vars = Vec::new();
        self.collect_variables(&mut vars);
        vars
    }

    fn collect_variables<'a>(&'a self, vars: &mut Vec<&'a PStr>) {
        match self {
            Term::Variable(var) => {
                if !vars.contains(&var) {
                    vars.push(var);
                }
            }
            Term::Compound(_, args) => {
                for arg in args.iter() {
                    arg.collect_variables(vars);
                }
            }
            _ => {}
        }
    }

    pub fn is_proper_list(&self) -> bool {
        match self {
            Term::Atom(name) if name == "[]" => true,
            Term::Compound(functor, args) if functor == "." && args.len() == 2 => {
                args[1].is_proper_list()
            }
            _ => false,
        }
    }

    pub fn to_list(&self) -> Option<Vec<Term>> {
        let mut elements = Vec::new();
        let mut current = self;

        loop {
            match current {
                Term::Atom(name) if name == "[]" => return Some(elements),
                Term::Compound(functor, args) if functor == "." && args.len() == 2 => {
                    elements.push(args[0].clone());
                    current = &args[1];
                }
                _ => return None,
            }
        }
    }

    pub fn from_list(elements: Vec<Term>) -> Term {
        elements.into_iter().rev().fold(
            Term::atom("[]"),
            |acc, elem| Term::compound(".", vec![elem, acc])
        )
    }

    pub fn as_variable(&self) -> Option<&PStr> {
        match self {
            Term::Variable(name) => Some(name),
            _ => None,
        }
    }

    pub fn as_atom(&self) -> Option<&PStr> {
        match self {
            Term::Atom(name) => Some(name),
            _ => None,
        }
    }

    pub fn as_number(&self) -> Option<i64> {
        match self {
            Term::Number(n) => Some(*n),
            _ => None,
        }
    }

    pub fn as_compound(&self) -> Option<(&PStr, &Vec<Term>)> {
        match self {
            Term::Compound(functor, args) => Some((functor, args)),
            _ => None,
        }
    }

    pub fn is_ground(&self) -> bool {
        match self {
            Term::Variable(_) => false,
            Term::Compound(_, args) => args.iter().all(|arg| arg.is_ground()),
            _ => true,
        }
    }

    pub fn size(&self) -> usize {
        match self {
            Term::Compound(_, args) => 1 + args.iter().map(|arg| arg.size()).sum::<usize>(),
            _ => 1,
        }
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Term::Atom(name) => write!(f, "{}", name),
            Term::Variable(name) => write!(f, "{}", name),
            Term::Number(n) => write!(f, "{}", n),
            Term::Compound(functor, args) => {
                if functor == "." && args.len() == 2 {
                    if let Some(list_elements) = self.to_list() {
                        write!(f, "[")?;
                        for (i, elem) in list_elements.iter().enumerate() {
                            if i > 0 { write!(f, ", ")?; }
                            write!(f, "{}", elem)?;
                        }
                        write!(f, "]")
                    } else {
                        write!(f, "[{}|{}]", args[0], args[1])
                    }
                } else {
                    write!(f, "{}(", functor)?;
                    for (i, arg) in args.iter().enumerate() {
                        if i > 0 { write!(f, ", ")?; }
                        write!(f, "{}", arg)?;
                    }
                    write!(f, ")")
                }
            }
        }
    }
}

/// A Prolog clause: either a fact or a rule
#[derive(Debug, Clone)]
pub struct Clause {
    pub head: Term,
    pub body: Vec<Term>,
}

impl Clause {
    pub fn fact(head: Term) -> Self {
        Clause { head, body: vec![] }
    }

    pub fn rule(head: Term, body: Vec<Term>) -> Self {
        Clause { head, body }
    }

    pub fn is_fact(&self) -> bool {
        self.body.is_empty()
    }

    pub fn is_rule(&self) -> bool {
        !self.body.is_empty()
    }

    pub fn head_functor_arity(&self) -> Option<(&str, usize)> {
        self.head.functor_arity()
    }

    pub fn variables(&self) -> Vec<&PStr> {
        let mut vars = self.head.variables();
        for goal in &self.body {
            for var in goal.variables() {
                if !vars.contains(&var) {
                    vars.push(var);
                }
            }
        }
        vars
    }

    pub fn is_ground(&self) -> bool {
        self.head.is_ground() && self.body.iter().all(|goal| goal.is_ground())
    }

    pub fn arity(&self) -> usize {
        self.head_functor_arity().map(|(_, arity)| arity).unwrap_or(0)
    }

    pub fn functor(&self) -> Option<&str> {
        self.head_functor_arity().map(|(functor, _)| functor)
    }
}

impl fmt::Display for Clause {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.head)?;
        if !self.body.is_empty() {
            write!(f, " :- ")?;
            for (i, goal) in self.body.iter().enumerate() {
                if i > 0 { write!(f, ", ")?; }
                write!(f, "{}", goal)?;
            }
        }
        Ok(())
    }
}

// Link to the test module
#[cfg(test)]
#[path = "ast_tests.rs"]
mod tests;
