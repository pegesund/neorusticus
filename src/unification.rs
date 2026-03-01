// Copyright 2025 Jonas Forsman
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// https://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.

// Project name: neorusticus
// Filename: unification.rs
// Creator: Jonas Forsman

//! Unification algorithm for Prolog terms
//! 
//! This module implements the core unification algorithm that determines
//! whether two terms can be made identical by substituting variables.
//! It includes occurs check to prevent infinite structures.

use std::collections::HashMap;
use std::cell::Cell;
use std::rc::Rc;
use crate::ast::{Term, PStr};

// Thread-local profiling counters for unification
thread_local! {
    pub static APPLY_SUBST_CALLS: Cell<u64> = Cell::new(0);
    pub static APPLY_SUBST_TERM_VISITS: Cell<u64> = Cell::new(0);
    pub static APPLY_SUBST_NS: Cell<u64> = Cell::new(0);
    pub static UNIFY_CALLS: Cell<u64> = Cell::new(0);
    pub static UNIFY_NS: Cell<u64> = Cell::new(0);
    pub static SUBST_SIZE_SUM: Cell<u64> = Cell::new(0);
    pub static SUBST_CLONE_NS: Cell<u64> = Cell::new(0);
    pub static SUBST_CLONE_COUNT: Cell<u64> = Cell::new(0);
}

pub fn reset_profiling() {
    APPLY_SUBST_CALLS.with(|c| c.set(0));
    APPLY_SUBST_TERM_VISITS.with(|c| c.set(0));
    APPLY_SUBST_NS.with(|c| c.set(0));
    UNIFY_CALLS.with(|c| c.set(0));
    UNIFY_NS.with(|c| c.set(0));
    SUBST_SIZE_SUM.with(|c| c.set(0));
    SUBST_CLONE_NS.with(|c| c.set(0));
    SUBST_CLONE_COUNT.with(|c| c.set(0));
}

pub fn print_profiling() {
    APPLY_SUBST_CALLS.with(|c| eprintln!("    apply_substitution calls: {} ({} term visits)",
        c.get(), APPLY_SUBST_TERM_VISITS.with(|v| v.get())));
    APPLY_SUBST_NS.with(|c| eprintln!("    apply_substitution total: {:.1}ms",
        c.get() as f64 / 1_000_000.0));
    UNIFY_CALLS.with(|c| eprintln!("    unify calls: {}", c.get()));
    UNIFY_NS.with(|c| eprintln!("    unify total: {:.1}ms", c.get() as f64 / 1_000_000.0));
    SUBST_SIZE_SUM.with(|c| eprintln!("    avg substitution size: {:.1}",
        c.get() as f64 / APPLY_SUBST_CALLS.with(|a| a.get().max(1)) as f64));
    SUBST_CLONE_COUNT.with(|c| eprintln!("    subst clones: {} ({:.1}ms)",
        c.get(), SUBST_CLONE_NS.with(|n| n.get()) as f64 / 1_000_000.0));
}

/// Variable substitution map - maps variable names to their bound terms.
/// Uses PStr keys for O(1) cloning.
pub type Substitution = HashMap<PStr, Term>;

/// Unification algorithm implementation
pub struct Unifier;

impl Unifier {
    /// Attempt to unify two terms, updating the substitution if successful
    /// 
    /// Returns true if unification succeeds, false otherwise.
    /// If successful, the substitution map is updated with any new bindings.
    /// 
    /// # Examples
    /// ```
    /// use std::collections::HashMap;
    /// use neorusticus::ast::Term;
    /// use neorusticus::unification::Unifier;
    ///
    /// let mut subst = HashMap::new();
    /// let term1 = Term::var("X");
    /// let term2 = Term::atom("hello");
    ///
    /// assert!(Unifier::unify(&term1, &term2, &mut subst));
    /// assert_eq!(subst.get("X"), Some(&Term::atom("hello")));
    /// ```
    pub fn unify(term1: &Term, term2: &Term, subst: &mut Substitution) -> bool {
        match (term1, term2) {
            (Term::Variable(var), term) | (term, Term::Variable(var)) => {
                Self::unify_variable(var, term, subst)
            }
            (Term::Atom(a1), Term::Atom(a2)) => a1 == a2,
            (Term::Number(n1), Term::Number(n2)) => n1 == n2,
            (Term::Compound(f1, args1), Term::Compound(f2, args2)) => {
                f1 == f2 &&
                args1.len() == args2.len() &&
                args1.iter().zip(args2.iter()).all(|(a1, a2)| Self::unify(a1, a2, subst))
            }
            _ => false,
        }
    }

    fn unify_variable(var: &PStr, term: &Term, subst: &mut Substitution) -> bool {
        if let Some(existing) = subst.get(var.as_str()).cloned() {
            Self::unify(&existing, term, subst)
        } else if let Term::Variable(other_var) = term {
            if var == other_var {
                return true;
            }
            if let Some(other_binding) = subst.get(other_var.as_str()).cloned() {
                Self::unify_variable(var, &other_binding, subst)
            } else {
                subst.insert(var.clone(), term.clone());
                true
            }
        } else if Self::occurs_check(var, term, subst) {
            false
        } else {
            subst.insert(var.clone(), term.clone());
            true
        }
    }

    fn occurs_check(var: &PStr, term: &Term, subst: &Substitution) -> bool {
        match term {
            Term::Variable(v) => {
                if v == var {
                    true
                } else if let Some(bound_term) = subst.get(v.as_str()) {
                    Self::occurs_check(var, bound_term, subst)
                } else {
                    false
                }
            }
            Term::Compound(_, args) => {
                args.iter().any(|arg| Self::occurs_check(var, arg, subst))
            }
            _ => false,
        }
    }
    
    /// Apply substitutions to a term, resolving all variable bindings
    /// 
    /// This follows the substitution chain to get the final value of any variables.
    /// For example, if X -> Y and Y -> atom, applying substitution to X gives atom.
    /// 
    /// # Examples
    /// ```
    /// use std::collections::HashMap;
    /// use neorusticus::ast::Term;
    /// use neorusticus::unification::Unifier;
    ///
    /// let mut subst = HashMap::new();
    /// subst.insert("X".into(), Term::atom("hello"));
    ///
    /// let term = Term::var("X");
    /// let result = Unifier::apply_substitution(&term, &subst);
    ///
    /// assert_eq!(result, Term::atom("hello"));
    /// ```
    pub fn apply_substitution(term: &Term, subst: &Substitution) -> Term {
        if subst.is_empty() {
            return term.clone();
        }
        Self::apply_subst_opt(term, subst).unwrap_or_else(|| term.clone())
    }

    /// Returns Some(new_term) if substitution changed the term, None if unchanged.
    /// This avoids allocating new compound terms when no variable is substituted,
    /// which is critical for performance with deeply nested ground terms (like tokens).
    fn apply_subst_opt(term: &Term, subst: &Substitution) -> Option<Term> {
        match term {
            Term::Variable(var) => {
                subst.get(var.as_str()).map(|replacement| {
                    Self::apply_subst_opt(replacement, subst)
                        .unwrap_or_else(|| replacement.clone())
                })
            }
            Term::Compound(functor, args) => {
                // Find first changed argument — only allocate if something changed
                for (i, arg) in args.iter().enumerate() {
                    if let Some(new_arg) = Self::apply_subst_opt(arg, subst) {
                        // Build new args: clone unchanged prefix, apply to rest
                        let mut new_args = Vec::with_capacity(args.len());
                        for j in 0..i {
                            new_args.push(args[j].clone()); // O(1) with Rc
                        }
                        new_args.push(new_arg);
                        for j in (i + 1)..args.len() {
                            new_args.push(Self::apply_subst_opt(&args[j], subst)
                                .unwrap_or_else(|| args[j].clone()));
                        }
                        return Some(Term::compound(functor.clone(), new_args));
                    }
                }
                None // No changes — caller reuses the original term
            }
            _ => None, // Atoms and numbers never change
        }
    }

    /// Apply substitutions to multiple terms
    pub fn apply_substitution_to_terms(terms: &[Term], subst: &Substitution) -> Vec<Term> {
        if subst.is_empty() {
            return terms.to_vec();
        }
        terms.iter()
            .map(|term| Self::apply_subst_opt(term, subst).unwrap_or_else(|| term.clone()))
            .collect()
    }
    
    /// Check if two terms are unifiable without actually performing the unification
    /// 
    /// This is useful for testing unifiability without modifying any substitution.
    /// It creates a temporary substitution internally and discards it after checking.
    pub fn can_unify(term1: &Term, term2: &Term) -> bool {
        let mut temp_subst = HashMap::new();
        Self::unify(term1, term2, &mut temp_subst)
    }
    
    /// Create a renamed copy of a term with fresh variables
    /// 
    /// This is useful for avoiding variable name conflicts when using clauses.
    /// The suffix is appended to all variable names in the term.
    /// 
    /// For example, renaming f(X, Y) with suffix "_1" produces f(X_1, Y_1).
    /// This is essential when using the same clause multiple times in a proof,
    /// as each use needs fresh variables to avoid unwanted bindings.
    pub fn rename_variables(term: &Term, suffix: &str) -> Term {
        match term {
            Term::Variable(var) => {
                Term::var(format!("{}{}", var, suffix))
            }
            Term::Compound(functor, args) => {
                let new_args: Vec<Term> = args.iter()
                    .map(|arg| Self::rename_variables(arg, suffix))
                    .collect();
                Term::Compound(functor.clone(), Rc::new(new_args))
            }
            _ => term.clone(),
        }
    }
    
    /// Get all variables mentioned in the substitution (both keys and values)
    /// 
    /// This collects variables from two places:
    /// 1. The keys of the substitution (variables that are bound)
    /// 2. Any variables that appear in the values (terms that variables are bound to)
    /// 
    /// The result is sorted alphabetically for consistent output.
    pub fn get_all_variables(subst: &Substitution) -> Vec<PStr> {
        let mut vars = Vec::new();

        for var in subst.keys() {
            if !vars.contains(var) {
                vars.push(var.clone());
            }
        }

        for term in subst.values() {
            for var in term.variables() {
                if !vars.contains(var) {
                    vars.push(var.clone());
                }
            }
        }

        vars.sort();
        vars
    }
    
    /// Compose two substitutions: apply subst2 to the results of subst1
    /// 
    /// Composition means: first apply subst1, then apply subst2 to the result.
    /// This is useful when combining substitutions from different unification steps.
    /// 
    /// For example:
    /// - subst1: {X -> Y}
    /// - subst2: {Y -> atom}
    /// - Result: {X -> atom, Y -> atom}
    pub fn compose_substitutions(subst1: &Substitution, subst2: &Substitution) -> Substitution {
        let mut result = HashMap::new();
        
        // Apply subst2 to all terms in subst1
        // This ensures that if subst1 has X -> Y and subst2 has Y -> atom,
        // the result will have X -> atom (not X -> Y)
        for (var, term) in subst1 {
            let new_term = Self::apply_substitution(term, subst2);
            result.insert(var.clone(), new_term);
        }
        
        // Add bindings from subst2 that aren't in subst1
        // These are new bindings that weren't affected by subst1
        for (var, term) in subst2 {
            if !result.contains_key(var) {
                result.insert(var.clone(), term.clone());
            }
        }
        
        result
    }
    
    /// Check if a substitution is idempotent (applying it twice gives the same result)
    /// 
    /// This is useful for debugging and ensuring substitutions are in normal form.
    /// A substitution is idempotent if no variable in a binding refers to another
    /// variable that's also bound in the substitution.
    /// 
    /// Non-idempotent example: {X -> Y, Y -> atom}
    /// Applying once to X gives Y, applying twice gives atom.
    /// 
    /// Idempotent example: {X -> atom, Y -> atom}
    /// Applying any number of times gives the same result.
    pub fn is_idempotent(subst: &Substitution) -> bool {
        let mut visited = std::collections::HashSet::new();
        for (var, term) in subst {
            visited.clear();
            if !Self::is_term_idempotent(var.as_str(), term, subst, &mut visited) {
                return false;
            }
        }
        true
    }

    fn is_term_idempotent(
        var: &str,
        term: &Term,
        subst: &Substitution,
        visited: &mut std::collections::HashSet<String>
    ) -> bool {
        if visited.contains(var) {
            return false;
        }
        visited.insert(var.to_string());

        match term {
            Term::Variable(v) => {
                if let Some(next_term) = subst.get(v.as_str()) {
                    if !Self::is_term_idempotent(v, next_term, subst, visited) {
                        return false;
                    }
                }
            }
            Term::Compound(_, args) => {
                for arg in args.iter() {
                    if let Term::Variable(v) = arg {
                        if let Some(next_term) = subst.get(v.as_str()) {
                            let mut new_visited = visited.clone();
                            if !Self::is_term_idempotent(v, next_term, subst, &mut new_visited) {
                                return false;
                            }
                        }
                    }
                }
            }
            _ => {}
        }

        let applied = Self::apply_substitution_with_cycle_detection(term, subst, visited);
        match applied {
            Some(result) => &result == term,
            None => false,
        }
    }

    fn apply_substitution_with_cycle_detection(
        term: &Term,
        subst: &Substitution,
        visited: &std::collections::HashSet<String>
    ) -> Option<Term> {
        match term {
            Term::Variable(var) => {
                if visited.contains(var.as_str()) {
                    return None;
                }
                if let Some(replacement) = subst.get(var.as_str()) {
                    let mut new_visited = visited.clone();
                    new_visited.insert(var.to_string());
                    Self::apply_substitution_with_cycle_detection(replacement, subst, &new_visited)
                } else {
                    Some(term.clone())
                }
            }
            Term::Compound(functor, args) => {
                let mut new_args = Vec::new();
                for arg in args.iter() {
                    match Self::apply_substitution_with_cycle_detection(arg, subst, visited) {
                        Some(new_arg) => new_args.push(new_arg),
                        None => return None,
                    }
                }
                Some(Term::Compound(functor.clone(), Rc::new(new_args)))
            }
            _ => Some(term.clone()),
        }
    }
    
    /// Remove identity bindings (X -> X) from a substitution
    /// 
    /// Identity bindings are redundant and can be safely removed.
    /// This cleans up the substitution by removing entries where a variable
    /// is bound to itself.
    /// 
    /// Note: X -> Y where X and Y are different variables is NOT an identity binding.
    /// Only X -> X (same variable name) is removed.
    pub fn remove_identity_bindings(subst: &mut Substitution) {
        subst.retain(|var, term| {
            match term {
                // Only remove if it's a variable with the same name
                Term::Variable(bound_var) => var != bound_var,
                // Keep all other bindings (atoms, numbers, compounds)
                _ => true,
            }
        });
    }
}

/// Utility functions for working with substitutions
pub mod substitution_utils {
    use super::*;
    
    /// Create a new empty substitution
    pub fn new() -> Substitution {
        HashMap::new()
    }
    
    /// Check if the substitution is empty
    pub fn is_empty(subst: &Substitution) -> bool {
        subst.is_empty()
    }
    
    /// Get the number of variable bindings
    pub fn len(subst: &Substitution) -> usize {
        subst.len()
    }
    
    /// Clear all bindings
    pub fn clear(subst: &mut Substitution) {
        subst.clear();
    }
    
    pub fn format_substitution(subst: &Substitution) -> String {
        if subst.is_empty() {
            "{}".to_string()
        } else {
            let mut bindings: Vec<String> = subst.iter()
                .map(|(var, term)| format!("{} -> {}", var, term))
                .collect();
            bindings.sort();
            format!("{{{}}}", bindings.join(", "))
        }
    }
}

// Link to the test module
#[cfg(test)]
#[path = "unification_tests.rs"]
mod tests;