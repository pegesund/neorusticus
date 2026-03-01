// Copyright 2025 Jonas Forsman
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// https://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.

// Project name: neorusticus
// Filename: builtins.rs
// Creator: Jonas Forsman

//! Built-in predicates for the Prolog engine
//! 
//! This module provides all the built-in predicates that are available in the Prolog system,
//! including arithmetic operations, unification, type checking, list operations, and control
//! predicates. Each predicate is implemented with proper error handling and type checking.

use crate::ast::Term;
use crate::error::{RuntimeError, RuntimeResult, levenshtein_distance};
use crate::unification::{Unifier, Substitution};

/// Built-in predicate handler
pub struct BuiltinPredicates;

impl BuiltinPredicates {
    /// Check if a predicate is built-in
    /// 
    /// This function is used by the engine to determine whether a goal should be
    /// handled by the built-in system or searched for in the user-defined clauses.
    /// The pattern matching groups predicates by category for clarity.
    pub fn is_builtin(functor: &str, arity: usize) -> bool {
        match (functor, arity) {
            // Arithmetic predicates
            // These evaluate arithmetic expressions and compare numeric values
            ("is", 2) | ("=:=", 2) | ("=\\=", 2) | (">", 2) | ("<", 2) | (">=", 2) | ("=<", 2) => true,
            
            // Unification predicates
            // These perform structural unification or check non-unifiability
            ("=", 2) | ("\\=", 2) => true,
            
            // Type checking predicates
            // These test the type of a term (with or without substitution applied)
            ("var", 1) | ("nonvar", 1) | ("atom", 1) | ("number", 1) | ("compound", 1) => true,
            
            // List operations
            ("append", 3) | ("member", 2) | ("length", 2) => true,
            ("sort", 2) | ("msort", 2) | ("nth0", 3) | ("nth1", 3) | ("last", 2) | ("reverse", 2) => true,
            ("between", 3) => true,

            // Structural equality (no unification, just compare)
            ("==", 2) | ("\\==", 2) => true,

            // Atom/string manipulation
            ("downcase_atom", 2) | ("upcase_atom", 2) => true,
            ("atom_string", 2) | ("atom_length", 2) | ("atom_concat", 3) => true,
            ("atom_chars", 2) | ("atom_number", 2) => true,
            ("sub_atom", 5) | ("sub_string", 5) => true,
            ("number_chars", 2) | ("number_codes", 2) => true,
            ("char_code", 2) => true,

            // Format
            ("format", 3) => true,

            // Functor inspection
            ("functor", 3) | ("arg", 3) | ("=..", 2) => true,
            ("copy_term", 2) => true,

            // Control predicates
            ("true", 0) | ("fail", 0) | ("!", 0) => true,

            // I/O predicates (basic)
            ("write", 1) | ("writeln", 1) | ("nl", 0) => true,

            _ => false,
        }
    }
    
    /// Execute a built-in predicate
    /// 
    /// This is the main dispatcher for built-in predicates. It:
    /// 1. Pattern matches on the goal to extract the functor and arguments
    /// 2. Dispatches to the appropriate handler function
    /// 3. Handles special atom predicates (true, fail, !, nl)
    /// 4. Returns appropriate errors for unknown predicates or type mismatches
    /// 
    /// The `context` parameter is used for cut operation, which sets a flag
    /// to prevent backtracking in the engine.
    pub fn execute(
        goal: &Term, 
        subst: &mut Substitution, 
        solutions: &mut Vec<Substitution>,
        context: &mut crate::engine::ExecutionContext
    ) -> RuntimeResult<()> {
        match goal {
            Term::Compound(functor, args) => {
                // Most built-in predicates are compound terms with arguments
                match (functor.as_str(), args.len()) {
                    // Arithmetic predicates
                    ("is", 2) => Self::handle_is(&args[0], &args[1], subst, solutions)?,
                    ("=:=", 2) => Self::handle_arithmetic_equal(&args[0], &args[1], subst, solutions)?,
                    ("=\\=", 2) => Self::handle_arithmetic_not_equal(&args[0], &args[1], subst, solutions)?,
                    (">", 2) => Self::handle_greater(&args[0], &args[1], subst, solutions)?,
                    ("<", 2) => Self::handle_less(&args[0], &args[1], subst, solutions)?,
                    (">=", 2) => Self::handle_greater_equal(&args[0], &args[1], subst, solutions)?,
                    ("=<", 2) => Self::handle_less_equal(&args[0], &args[1], subst, solutions)?,
                    
                    // Unification predicates
                    ("=", 2) => Self::handle_unify(&args[0], &args[1], subst, solutions),
                    ("\\=", 2) => Self::handle_not_unify(&args[0], &args[1], subst, solutions),
                    
                    // Type checking predicates
                    ("var", 1) => Self::handle_var(&args[0], subst, solutions),
                    ("nonvar", 1) => Self::handle_nonvar(&args[0], subst, solutions),
                    ("atom", 1) => Self::handle_atom(&args[0], subst, solutions),
                    ("number", 1) => Self::handle_number(&args[0], subst, solutions),
                    ("compound", 1) => Self::handle_compound(&args[0], subst, solutions),
                    
                    // List operations
                    ("append", 3) => Self::handle_append(&args[0], &args[1], &args[2], subst, solutions)?,
                    ("member", 2) => Self::handle_member(&args[0], &args[1], subst, solutions)?,
                    ("length", 2) => Self::handle_length(&args[0], &args[1], subst, solutions)?,
                    ("sort", 2) => Self::handle_sort(&args[0], &args[1], subst, solutions)?,
                    ("msort", 2) => Self::handle_msort(&args[0], &args[1], subst, solutions)?,
                    ("nth0", 3) => Self::handle_nth0(&args[0], &args[1], &args[2], subst, solutions)?,
                    ("nth1", 3) => Self::handle_nth1(&args[0], &args[1], &args[2], subst, solutions)?,
                    ("last", 2) => Self::handle_last(&args[0], &args[1], subst, solutions)?,
                    ("reverse", 2) => Self::handle_reverse(&args[0], &args[1], subst, solutions)?,
                    ("between", 3) => Self::handle_between(&args[0], &args[1], &args[2], subst, solutions)?,

                    // Structural equality
                    ("==", 2) => Self::handle_struct_eq(&args[0], &args[1], subst, solutions),
                    ("\\==", 2) => Self::handle_struct_neq(&args[0], &args[1], subst, solutions),

                    // Atom/string manipulation
                    ("downcase_atom", 2) => Self::handle_downcase_atom(&args[0], &args[1], subst, solutions)?,
                    ("upcase_atom", 2) => Self::handle_upcase_atom(&args[0], &args[1], subst, solutions)?,
                    ("atom_string", 2) => Self::handle_atom_string(&args[0], &args[1], subst, solutions),
                    ("atom_length", 2) => Self::handle_atom_length(&args[0], &args[1], subst, solutions)?,
                    ("atom_concat", 3) => Self::handle_atom_concat(&args[0], &args[1], &args[2], subst, solutions)?,
                    ("atom_chars", 2) => Self::handle_atom_chars(&args[0], &args[1], subst, solutions)?,
                    ("atom_number", 2) => Self::handle_atom_number(&args[0], &args[1], subst, solutions)?,
                    ("sub_atom", 5) => Self::handle_sub_atom(&args[0], &args[1], &args[2], &args[3], &args[4], subst, solutions)?,
                    ("sub_string", 5) => Self::handle_sub_atom(&args[0], &args[1], &args[2], &args[3], &args[4], subst, solutions)?,
                    ("number_chars", 2) => Self::handle_number_chars(&args[0], &args[1], subst, solutions)?,
                    ("number_codes", 2) => Self::handle_number_codes(&args[0], &args[1], subst, solutions)?,
                    ("char_code", 2) => Self::handle_char_code(&args[0], &args[1], subst, solutions)?,

                    // Format
                    ("format", 3) => Self::handle_format(&args[0], &args[1], &args[2], subst, solutions)?,

                    // Functor inspection
                    ("functor", 3) => Self::handle_functor(&args[0], &args[1], &args[2], subst, solutions)?,
                    ("arg", 3) => Self::handle_arg(&args[0], &args[1], &args[2], subst, solutions)?,
                    ("=..", 2) => Self::handle_univ(&args[0], &args[1], subst, solutions)?,
                    ("copy_term", 2) => Self::handle_copy_term(&args[0], &args[1], subst, solutions),

                    // I/O predicates
                    ("write", 1) => Self::handle_write(&args[0], subst, solutions),
                    ("writeln", 1) => Self::handle_writeln(&args[0], subst, solutions),
                    
                    _ => return Err(RuntimeError::PredicateNotFound {
                        functor: functor.to_string(),
                        arity: args.len(),
                        suggestion: Self::suggest_predicate(functor, args.len()),
                    }),
                }
            }
            Term::Atom(functor) => {
                match functor.as_str() {
                    "true" => solutions.push(subst.clone()),
                    "fail" => {} // Don't add any solutions
                    "!" => {
                        // Cut: succeed and set cut flag
                        context.cut();
                        solutions.push(subst.clone());
                    }
                    "nl" => {
                        println!(); // Print newline
                        solutions.push(subst.clone());
                    }
                    _ => return Err(RuntimeError::PredicateNotFound {
                        functor: functor.to_string(),
                        arity: 0,
                        suggestion: Self::suggest_predicate(functor, 0),
                    }),
                }
            }
            _ => return Err(RuntimeError::TypeMismatch {
                expected: "compound term or atom".to_string(),
                found: goal.clone(),
                context: "predicate call".to_string(),
            }),
        }
        Ok(())
    }
    
    /// Suggest similar predicate names for typos
    /// 
    /// Uses the Levenshtein distance algorithm to find the most similar built-in
    /// predicate to what the user typed. This helps users discover typos and
    /// learn the correct predicate names.
    /// 
    /// The algorithm:
    /// 1. Computes edit distance between the input and each known predicate
    /// 2. Adds a penalty for arity mismatches (0.5 per difference)
    /// 3. Returns the best match if the score is reasonable (≤ 4.0)
    /// 
    /// This provides helpful "Did you mean...?" suggestions in error messages.
    fn suggest_predicate(functor: &str, arity: usize) -> Option<String> {
        let known_predicates = vec![
            ("is", 2), ("=:=", 2), ("=\\=", 2), (">", 2), ("<", 2), (">=", 2), ("=<", 2),
            ("=", 2), ("\\=", 2), ("var", 1), ("nonvar", 1), ("atom", 1), ("number", 1),
            ("compound", 1), ("append", 3), ("member", 2), ("length", 2), ("true", 0), 
            ("fail", 0), ("write", 1), ("nl", 0)
        ];
        
        let mut best_match = None;
        let mut best_score = f64::MAX;
        
        for (pred_name, pred_arity) in known_predicates {
            // Calculate name similarity using Levenshtein distance
            let name_distance = levenshtein_distance(functor, pred_name) as f64;
            
            // Calculate arity penalty - exact arity match gets no penalty
            // This helps distinguish between predicates with the same name but different arities
            let arity_penalty = if arity == pred_arity {
                0.0
            } else {
                (arity as i32 - pred_arity as i32).abs() as f64 * 0.5
            };
            
            let total_score = name_distance + arity_penalty;
            
            // Only suggest if the name is reasonably similar (distance <= 3)
            if name_distance <= 3.0 && total_score < best_score {
                best_score = total_score;
                best_match = Some(format!("{}/{}", pred_name, pred_arity));
            }
        }
        
        // Only return suggestion if the score is reasonable
        // This avoids suggesting completely unrelated predicates
        if best_score <= 4.0 {
            best_match
        } else {
            None
        }
    }
    
    // Arithmetic evaluation with comprehensive error handling
    /// 
    /// Recursively evaluates arithmetic expressions to produce an i64 value.
    /// This function handles:
    /// - Simple numbers (return as-is)
    /// - Variables (must be bound to a numeric value)
    /// - Compound expressions with operators (+, -, *, //, mod, abs, max, min)
    /// 
    /// All operations use checked arithmetic to detect overflow. The special case
    /// of abs(i64::MIN) is handled explicitly since it would overflow i64::MAX.
    /// 
    /// The recursion allows complex nested expressions like: (2 + 3) * (4 - 1)
    pub(crate) fn evaluate_arithmetic(term: &Term, subst: &Substitution) -> RuntimeResult<i64> {
        // First, apply any existing substitutions to resolve variables
        let resolved = Unifier::apply_substitution(term, subst);
        match &resolved {
            Term::Number(n) => Ok(*n),
            Term::Variable(var) => {
                // Variables must be instantiated before arithmetic evaluation
                Err(RuntimeError::UninstantiatedVariable {
                    variable: var.to_string(),
                    context: "arithmetic evaluation".to_string(),
                })
            },
            Term::Compound(op, args) => {
                // Dispatch based on operator and arity
                match (op.as_str(), args.len()) {
                    ("+", 2) => {
                        // Binary addition with overflow check
                        let left = Self::evaluate_arithmetic(&args[0], subst)?;
                        let right = Self::evaluate_arithmetic(&args[1], subst)?;
                        left.checked_add(right).ok_or_else(|| RuntimeError::ArithmeticError {
                            operation: "+".to_string(),
                            operands: args.to_vec(),
                            reason: "Integer overflow".to_string(),
                        })
                    }
                    ("-", 2) => {
                        let left = Self::evaluate_arithmetic(&args[0], subst)?;
                        let right = Self::evaluate_arithmetic(&args[1], subst)?;
                        left.checked_sub(right).ok_or_else(|| RuntimeError::ArithmeticError {
                            operation: "-".to_string(),
                            operands: args.to_vec(),
                            reason: "Integer overflow".to_string(),
                        })
                    }
                    ("-", 1) => {
                        // Unary minus
                        let operand = Self::evaluate_arithmetic(&args[0], subst)?;
                        operand.checked_neg().ok_or_else(|| RuntimeError::ArithmeticError {
                            operation: "unary -".to_string(),
                            operands: args.to_vec(),
                            reason: "Integer overflow".to_string(),
                        })
                    }
                    ("*", 2) => {
                        let left = Self::evaluate_arithmetic(&args[0], subst)?;
                        let right = Self::evaluate_arithmetic(&args[1], subst)?;
                        left.checked_mul(right).ok_or_else(|| RuntimeError::ArithmeticError {
                            operation: "*".to_string(),
                            operands: args.to_vec(),
                            reason: "Integer overflow".to_string(),
                        })
                    }
                    ("//", 2) => {
                        let left = Self::evaluate_arithmetic(&args[0], subst)?;
                        let right = Self::evaluate_arithmetic(&args[1], subst)?;
                        if right == 0 {
                            Err(RuntimeError::DivisionByZero {
                                expression: resolved.clone(),
                            })
                        } else {
                            Ok(left / right)
                        }
                    }
                    ("mod", 2) => {
                        let left = Self::evaluate_arithmetic(&args[0], subst)?;
                        let right = Self::evaluate_arithmetic(&args[1], subst)?;
                        if right == 0 {
                            Err(RuntimeError::DivisionByZero {
                                expression: resolved.clone(),
                            })
                        } else {
                            Ok(left % right)
                        }
                    }
                    ("abs", 1) => {
                        // Absolute value with special handling for i64::MIN
                        let operand = Self::evaluate_arithmetic(&args[0], subst)?;
                        // Handle i64::MIN special case - abs would overflow
                        // i64::MIN is -9223372036854775808, but i64::MAX is 9223372036854775807
                        // So abs(i64::MIN) would be 9223372036854775808, which overflows
                        if operand == i64::MIN {
                            Err(RuntimeError::ArithmeticError {
                                operation: "abs".to_string(),
                                operands: args.to_vec(),
                                reason: "Integer overflow: abs(i64::MIN) exceeds i64::MAX".to_string(),
                            })
                        } else {
                            Ok(operand.abs())
                        }
                    }
                    ("max", 2) => {
                        let left = Self::evaluate_arithmetic(&args[0], subst)?;
                        let right = Self::evaluate_arithmetic(&args[1], subst)?;
                        Ok(left.max(right))
                    }
                    ("min", 2) => {
                        let left = Self::evaluate_arithmetic(&args[0], subst)?;
                        let right = Self::evaluate_arithmetic(&args[1], subst)?; 
                        Ok(left.min(right))
                    }
                    _ => Err(RuntimeError::TypeMismatch {
                        expected: "arithmetic expression".to_string(),
                        found: resolved.clone(),
                        context: "arithmetic evaluation".to_string(),
                    }),
                }
            }
            _ => Err(RuntimeError::TypeMismatch {
                expected: "number or arithmetic expression".to_string(),
                found: resolved.clone(),
                context: "arithmetic evaluation".to_string(),
            }),
        }
    }
    
    // Arithmetic predicates
    
    /// Handle the 'is' predicate: X is Expression
    /// 
    /// Evaluates the arithmetic expression on the right and attempts to unify
    /// the result with the left term. This is how Prolog performs arithmetic:
    /// - If left is a variable, it gets bound to the computed value
    /// - If left is a number, it must equal the computed value
    /// - If left is a compound term, unification rules apply
    /// 
    /// Example: X is 2 + 3 will bind X to 5
    pub(crate) fn handle_is(left: &Term, right: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let value = Self::evaluate_arithmetic(right, subst)?;
        let result_term = Term::Number(value);
        let mut new_subst = subst.clone();
        if Unifier::unify(left, &result_term, &mut new_subst) {
            solutions.push(new_subst);
        }
        Ok(())
    }
    
    /// Handle arithmetic equality: Expr1 =:= Expr2
    /// 
    /// Evaluates both expressions and succeeds if they produce the same value.
    /// Unlike unification (=), this performs arithmetic evaluation first.
    /// Example: 2+3 =:= 5 succeeds, but 2+3 = 5 fails (structures differ)
    pub(crate) fn handle_arithmetic_equal(left: &Term, right: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let left_val = Self::evaluate_arithmetic(left, subst)?;
        let right_val = Self::evaluate_arithmetic(right, subst)?;
        if left_val == right_val {
            solutions.push(subst.clone());
        }
        Ok(())
    }
    
    pub(crate) fn handle_arithmetic_not_equal(left: &Term, right: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let left_val = Self::evaluate_arithmetic(left, subst)?;
        let right_val = Self::evaluate_arithmetic(right, subst)?;
        if left_val != right_val {
            solutions.push(subst.clone());
        }
        Ok(())
    }
    
    pub(crate) fn handle_greater(left: &Term, right: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let left_val = Self::evaluate_arithmetic(left, subst)?;
        let right_val = Self::evaluate_arithmetic(right, subst)?;
        if left_val > right_val {
            solutions.push(subst.clone());
        }
        Ok(())
    }
    
    pub(crate) fn handle_less(left: &Term, right: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let left_val = Self::evaluate_arithmetic(left, subst)?;
        let right_val = Self::evaluate_arithmetic(right, subst)?;
        if left_val < right_val {
            solutions.push(subst.clone());
        }
        Ok(())
    }
    
    pub(crate) fn handle_greater_equal(left: &Term, right: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let left_val = Self::evaluate_arithmetic(left, subst)?;
        let right_val = Self::evaluate_arithmetic(right, subst)?;
        if left_val >= right_val {
            solutions.push(subst.clone());
        }
        Ok(())
    }
    
    pub(crate) fn handle_less_equal(left: &Term, right: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let left_val = Self::evaluate_arithmetic(left, subst)?;
        let right_val = Self::evaluate_arithmetic(right, subst)?;
        if left_val <= right_val {
            solutions.push(subst.clone());
        }
        Ok(())
    }
    
    // Unification predicates
    
    /// Handle unification: Term1 = Term2
    /// 
    /// Attempts to make two terms identical through variable substitution.
    /// This is structural unification - it doesn't evaluate arithmetic.
    /// Creates a new substitution that includes any new bindings needed.
    /// 
    /// Example: f(X, 2) = f(1, Y) succeeds with X->1, Y->2
    pub(crate) fn handle_unify(left: &Term, right: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) {
        let mut new_subst = subst.clone();
        if Unifier::unify(left, right, &mut new_subst) {
            solutions.push(new_subst);
        }
    }
    
    /// Handle non-unification: Term1 \= Term2
    /// 
    /// Succeeds if the terms cannot be unified. This is the negation of =.
    /// Note: We test unification on a copy of the substitution to avoid
    /// modifying the original if unification would succeed.
    /// 
    /// Example: 1 \= 2 succeeds, X \= X fails
    pub(crate) fn handle_not_unify(left: &Term, right: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) {
        let mut test_subst = subst.clone();
        if !Unifier::unify(left, right, &mut test_subst) {
            solutions.push(subst.clone());
        }
    }
    
    // Type checking predicates
    
    /// Check if a term is an unbound variable
    /// 
    /// First applies substitutions to see if the variable is bound.
    /// Succeeds only if the result is still a variable (unbound).
    /// Example: var(X) succeeds if X is unbound, fails if X = 5
    pub(crate) fn handle_var(term: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) {
        let resolved = Unifier::apply_substitution(term, subst);
        if matches!(resolved, Term::Variable(_)) {
            solutions.push(subst.clone());
        }
    }
    
    /// Check if a term is not a variable (or is a bound variable)
    /// 
    /// The opposite of var/1. Succeeds if the term is an atom, number,
    /// compound, or a variable that's bound to a non-variable.
    pub(crate) fn handle_nonvar(term: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) {
        let resolved = Unifier::apply_substitution(term, subst);
        if !matches!(resolved, Term::Variable(_)) {
            solutions.push(subst.clone());
        }
    }
    
    /// Check if a term is an atom
    /// 
    /// Atoms are constants like 'hello', 'foo', or '[]'.
    /// Variables bound to atoms also succeed.
    pub(crate) fn handle_atom(term: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) {
        let resolved = Unifier::apply_substitution(term, subst);
        if matches!(resolved, Term::Atom(_)) {
            solutions.push(subst.clone());
        }
    }
    
    /// Check if a term is a number
    /// 
    /// Succeeds for integer literals or variables bound to numbers.
    pub(crate) fn handle_number(term: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) {
        let resolved = Unifier::apply_substitution(term, subst);
        if matches!(resolved, Term::Number(_)) {
            solutions.push(subst.clone());
        }
    }
    
    /// Check if a term is a compound term
    /// 
    /// Compound terms have a functor and arguments, like f(a, b).
    /// Note: In Prolog, f() with zero arguments is still compound, not an atom.
    pub(crate) fn handle_compound(term: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) {
        let resolved = Unifier::apply_substitution(term, subst);
        if matches!(resolved, Term::Compound(_, _)) {
            solutions.push(subst.clone());
        }
    }
    
    // List operations
    
    /// Handle list concatenation: append(List1, List2, Result)
    /// 
    /// This implements the classic Prolog append predicate with two clauses:
    /// 1. Base case: append([], L, L) - appending empty list to L gives L
    /// 2. Recursive case: append([H|T], L, [H|R]) :- append(T, L, R)
    /// 
    /// The implementation generates unique variable names to avoid conflicts
    /// during recursion. It also includes a depth check to prevent stack
    /// overflow on very long lists (limit of 100 elements).
    /// 
    /// This predicate can be used in multiple modes:
    /// - append([1,2], [3,4], X) - concatenate two lists
    /// - append(X, Y, [1,2,3]) - find ways to split a list
    /// - append([1|X], [3], [1,2,3]) - find middle elements
    pub(crate) fn handle_append(list1: &Term, list2: &Term, result: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        // Base case: append([], L, L).
        let mut subst1 = subst.clone();
        let empty_list = Term::atom("[]");
        if Unifier::unify(list1, &empty_list, &mut subst1) &&
           Unifier::unify(list2, result, &mut subst1) {
            solutions.push(subst1);
        }

        // Recursive case: append([H|T], L, [H|R]) :- append(T, L, R).
        // Generate unique variable names to avoid conflicts
        // We use the current solution count and substitution size for uniqueness
        let var_suffix = format!("_{}", solutions.len() + subst.len());
        let h_var = Term::var(format!("H{}", var_suffix));
        let t_var = Term::var(format!("T{}", var_suffix));
        let r_var = Term::var(format!("R{}", var_suffix));

        // Create patterns for unification
        let list1_pattern = Term::compound(".", vec![h_var.clone(), t_var.clone()]);
        let result_pattern = Term::compound(".", vec![h_var.clone(), r_var.clone()]);
        
        let mut subst2 = subst.clone();
        if Unifier::unify(list1, &list1_pattern, &mut subst2) && 
           Unifier::unify(result, &result_pattern, &mut subst2) {
            
            // Apply substitutions to get the actual terms for recursion
            let resolved_t = Unifier::apply_substitution(&t_var, &subst2);
            let resolved_list2 = Unifier::apply_substitution(list2, &subst2);
            let resolved_r = Unifier::apply_substitution(&r_var, &subst2);
            
            // Add depth check to prevent infinite recursion
            // This limits recursion to lists of length < 100
            if Self::get_list_length(&resolved_t).unwrap_or(0) < 100 {
                // Recursive call: append(T, L, R)
                Self::handle_append(&resolved_t, &resolved_list2, &resolved_r, &mut subst2, solutions)?;
            }
        }
        Ok(())
    }
    
    /// Helper function to safely get list length
    /// 
    /// Returns Some(length) for proper lists ending in []
    /// Returns None for improper lists or lists containing variables
    /// This is used to implement the recursion depth limit in append/3
    pub(crate) fn get_list_length(term: &Term) -> Option<usize> {
        match term {
            Term::Atom(name) if name == "[]" => Some(0),
            Term::Compound(functor, args) if functor == "." && args.len() == 2 => {
                // Recursively count elements in the tail
                Self::get_list_length(&args[1]).map(|len| len + 1)
            }
            _ => None, // Not a proper list or contains variables
        }
    }
    
    /// Handle list membership: member(Element, List)
    /// 
    /// Checks if Element is a member of List, or generates all members.
    /// Implements two clauses:
    /// 1. member(X, [H|T]) :- X = H. (element is the head)
    /// 2. member(X, [H|T]) :- member(X, T). (element is in the tail)
    /// 
    /// This predicate can be used in multiple modes:
    /// - member(2, [1,2,3]) - check if 2 is in the list
    /// - member(X, [1,2,3]) - generate all members
    /// - member(2, X) - error (list must be instantiated)
    /// 
    /// The implementation is naturally recursive, checking the head first,
    /// then recursively checking the tail.
    pub(crate) fn handle_member(element: &Term, list: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let resolved_list = Unifier::apply_substitution(list, subst);
        
        match resolved_list {
            Term::Compound(ref functor, ref args) if functor == "." && args.len() == 2 => {
                // Case 1: member(X, [H|T]) :- X = H.
                // Try to unify the element with the head of the list
                let mut subst1 = subst.clone();
                if Unifier::unify(element, &args[0], &mut subst1) {
                    solutions.push(subst1);
                }
                
                // Case 2: member(X, [H|T]) :- member(X, T).
                // Recursively check the tail
                Self::handle_member(element, &args[1], subst, solutions)?;
            }
            Term::Atom(ref name) if name == "[]" => {
                // Empty list - member fails (no solutions added)
            }
            Term::Variable(_) => {
                // List must be instantiated for member/2 to work
                return Err(RuntimeError::UninstantiatedVariable {
                    variable: format!("{}", resolved_list),
                    context: "member/2 second argument".to_string(),
                });
            }
            _ => {
                // Not a valid list structure
                return Err(RuntimeError::InvalidListStructure {
                    term: resolved_list,
                    expected: "proper list".to_string(),
                });
            }
        }
        Ok(())
    }
    
    /// Handle list length: length(List, Length)
    /// 
    /// Computes or checks the length of a list.
    /// The list must be instantiated (no unbound variables).
    /// 
    /// Modes of use:
    /// - length([1,2,3], X) - compute length, bind X to 3
    /// - length([1,2,3], 3) - check that length is 3
    /// - length(X, 3) - error (can't generate lists of given length)
    /// 
    /// The implementation walks the list structure counting elements.
    pub(crate) fn handle_length(list: &Term, length: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let resolved_list = Unifier::apply_substitution(list, subst);
        
        match Self::calculate_list_length(&resolved_list) {
            Ok(len) => {
                // Create a number term with the computed length
                let length_term = Term::Number(len);
                let mut new_subst = subst.clone();
                // Try to unify with the provided length term
                if Unifier::unify(length, &length_term, &mut new_subst) {
                    solutions.push(new_subst);
                }
            }
            Err(e) => return Err(e),
        }
        Ok(())
    }
    
    /// Calculate the length of a list
    /// 
    /// Recursively walks the list structure counting elements.
    /// Returns an error if:
    /// - The list contains unbound variables
    /// - The structure is not a proper list (doesn't end with [])
    /// 
    /// This is a helper for length/2 that does the actual counting.
    pub(crate) fn calculate_list_length(list: &Term) -> RuntimeResult<i64> {
        match list {
            Term::Atom(name) if name == "[]" => Ok(0),
            Term::Compound(functor, args) if functor == "." && args.len() == 2 => {
                // Recursively count the tail and add 1 for the head
                let tail_len = Self::calculate_list_length(&args[1])?;
                Ok(tail_len + 1)
            }
            Term::Variable(_) => Err(RuntimeError::UninstantiatedVariable {
                variable: format!("{}", list),
                context: "length/2 first argument".to_string(),
            }),
            _ => Err(RuntimeError::InvalidListStructure {
                term: list.clone(),
                expected: "proper list".to_string(),
            }),
        }
    }
    
    // I/O predicates
    
    /// Handle output: write(Term)
    /// 
    /// Outputs a term to standard output. Variables are shown with their
    /// current bindings applied. Always succeeds after writing.
    /// 
    /// Note: This uses print! without a newline, so multiple writes
    /// appear on the same line. Use nl/0 to output a newline.
    pub(crate) fn handle_write(term: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) {
        // Apply substitutions to show the current value of any variables
        let resolved = Unifier::apply_substitution(term, subst);
        print!("{}", resolved);
        // write/1 always succeeds
        solutions.push(subst.clone());
    }
    
    // ===== New builtins for grammar checker support =====

    /// Convert a Prolog list term to a Vec<Term>
    fn list_to_vec(list: &Term) -> RuntimeResult<Vec<Term>> {
        let mut result = Vec::new();
        let mut current = list.clone();
        loop {
            match current {
                Term::Atom(ref name) if name == "[]" => break,
                Term::Compound(ref f, ref args) if f == "." && args.len() == 2 => {
                    result.push(args[0].clone());
                    current = args[1].clone();
                }
                _ => return Err(RuntimeError::InvalidListStructure {
                    term: current,
                    expected: "proper list".to_string(),
                }),
            }
        }
        Ok(result)
    }

    /// Convert a Vec<Term> to a Prolog list term
    fn vec_to_list(terms: Vec<Term>) -> Term {
        let mut list = Term::atom("[]");
        for term in terms.into_iter().rev() {
            list = Term::compound(".", vec![term, list]);
        }
        list
    }

    /// Resolve a term to its string representation (for atom operations)
    fn term_to_atom_str(term: &Term, subst: &Substitution) -> Option<String> {
        let resolved = Unifier::apply_substitution(term, subst);
        match resolved {
            Term::Atom(s) => Some(s.to_string()),
            Term::Number(n) => Some(n.to_string()),
            _ => None,
        }
    }

    // --- Structural equality ---

    pub(crate) fn handle_struct_eq(left: &Term, right: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) {
        let resolved_left = Unifier::apply_substitution(left, subst);
        let resolved_right = Unifier::apply_substitution(right, subst);
        if resolved_left == resolved_right {
            solutions.push(subst.clone());
        }
    }

    pub(crate) fn handle_struct_neq(left: &Term, right: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) {
        let resolved_left = Unifier::apply_substitution(left, subst);
        let resolved_right = Unifier::apply_substitution(right, subst);
        if resolved_left != resolved_right {
            solutions.push(subst.clone());
        }
    }

    // --- between/3 ---

    pub(crate) fn handle_between(low: &Term, high: &Term, x: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let lo = Self::evaluate_arithmetic(low, subst)?;
        let hi = Self::evaluate_arithmetic(high, subst)?;
        for i in lo..=hi {
            let num = Term::Number(i);
            let mut new_subst = subst.clone();
            if Unifier::unify(x, &num, &mut new_subst) {
                solutions.push(new_subst);
            }
        }
        Ok(())
    }

    // --- sort/2, msort/2 ---

    pub(crate) fn handle_sort(list: &Term, sorted: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let resolved = Unifier::apply_substitution(list, subst);
        let mut elems = Self::list_to_vec(&resolved)?;
        elems.sort_by(|a, b| format!("{}", a).cmp(&format!("{}", b)));
        elems.dedup();
        let sorted_list = Self::vec_to_list(elems);
        let mut new_subst = subst.clone();
        if Unifier::unify(sorted, &sorted_list, &mut new_subst) {
            solutions.push(new_subst);
        }
        Ok(())
    }

    pub(crate) fn handle_msort(list: &Term, sorted: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let resolved = Unifier::apply_substitution(list, subst);
        let mut elems = Self::list_to_vec(&resolved)?;
        elems.sort_by(|a, b| format!("{}", a).cmp(&format!("{}", b)));
        // msort does NOT dedup
        let sorted_list = Self::vec_to_list(elems);
        let mut new_subst = subst.clone();
        if Unifier::unify(sorted, &sorted_list, &mut new_subst) {
            solutions.push(new_subst);
        }
        Ok(())
    }

    // --- nth0/3, nth1/3 ---

    pub(crate) fn handle_nth0(n: &Term, list: &Term, elem: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let resolved_list = Unifier::apply_substitution(list, subst);
        let elems = Self::list_to_vec(&resolved_list)?;
        let resolved_n = Unifier::apply_substitution(n, subst);

        match resolved_n {
            Term::Number(idx) => {
                if idx >= 0 && (idx as usize) < elems.len() {
                    let mut new_subst = subst.clone();
                    if Unifier::unify(elem, &elems[idx as usize], &mut new_subst) {
                        solutions.push(new_subst);
                    }
                }
            }
            Term::Variable(_) => {
                for (i, e) in elems.iter().enumerate() {
                    let mut new_subst = subst.clone();
                    let idx_term = Term::Number(i as i64);
                    if Unifier::unify(n, &idx_term, &mut new_subst) &&
                       Unifier::unify(elem, e, &mut new_subst) {
                        solutions.push(new_subst);
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    pub(crate) fn handle_nth1(n: &Term, list: &Term, elem: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let resolved_list = Unifier::apply_substitution(list, subst);
        let elems = Self::list_to_vec(&resolved_list)?;
        let resolved_n = Unifier::apply_substitution(n, subst);

        match resolved_n {
            Term::Number(idx) => {
                let idx0 = idx - 1;
                if idx0 >= 0 && (idx0 as usize) < elems.len() {
                    let mut new_subst = subst.clone();
                    if Unifier::unify(elem, &elems[idx0 as usize], &mut new_subst) {
                        solutions.push(new_subst);
                    }
                }
            }
            Term::Variable(_) => {
                for (i, e) in elems.iter().enumerate() {
                    let mut new_subst = subst.clone();
                    let idx_term = Term::Number((i + 1) as i64);
                    if Unifier::unify(n, &idx_term, &mut new_subst) &&
                       Unifier::unify(elem, e, &mut new_subst) {
                        solutions.push(new_subst);
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    // --- last/2, reverse/2 ---

    pub(crate) fn handle_last(list: &Term, elem: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let resolved = Unifier::apply_substitution(list, subst);
        let elems = Self::list_to_vec(&resolved)?;
        if let Some(last) = elems.last() {
            let mut new_subst = subst.clone();
            if Unifier::unify(elem, last, &mut new_subst) {
                solutions.push(new_subst);
            }
        }
        Ok(())
    }

    pub(crate) fn handle_reverse(list: &Term, reversed: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let resolved = Unifier::apply_substitution(list, subst);
        let mut elems = Self::list_to_vec(&resolved)?;
        elems.reverse();
        let rev_list = Self::vec_to_list(elems);
        let mut new_subst = subst.clone();
        if Unifier::unify(reversed, &rev_list, &mut new_subst) {
            solutions.push(new_subst);
        }
        Ok(())
    }

    // --- Atom/string manipulation ---

    pub(crate) fn handle_downcase_atom(input: &Term, output: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        if let Some(s) = Self::term_to_atom_str(input, subst) {
            let lower = Term::atom(s.to_lowercase());
            let mut new_subst = subst.clone();
            if Unifier::unify(output, &lower, &mut new_subst) {
                solutions.push(new_subst);
            }
        }
        Ok(())
    }

    pub(crate) fn handle_upcase_atom(input: &Term, output: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        if let Some(s) = Self::term_to_atom_str(input, subst) {
            let upper = Term::atom(s.to_uppercase());
            let mut new_subst = subst.clone();
            if Unifier::unify(output, &upper, &mut new_subst) {
                solutions.push(new_subst);
            }
        }
        Ok(())
    }

    pub(crate) fn handle_atom_string(atom: &Term, string: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) {
        // In our engine, atoms and strings are the same type.
        // atom_string/2 can also convert numbers to atom form.
        let resolved = Unifier::apply_substitution(atom, subst);
        match &resolved {
            Term::Atom(_) => {
                let mut new_subst = subst.clone();
                if Unifier::unify(atom, string, &mut new_subst) {
                    solutions.push(new_subst);
                }
            }
            Term::Number(n) => {
                let s = Term::atom(n.to_string());
                let mut new_subst = subst.clone();
                if Unifier::unify(string, &s, &mut new_subst) {
                    solutions.push(new_subst);
                }
            }
            _ => {
                // Try the other direction: string -> atom
                let resolved_str = Unifier::apply_substitution(string, subst);
                if let Term::Atom(_) = resolved_str {
                    let mut new_subst = subst.clone();
                    if Unifier::unify(atom, string, &mut new_subst) {
                        solutions.push(new_subst);
                    }
                }
            }
        }
    }

    pub(crate) fn handle_atom_length(atom: &Term, length: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        if let Some(s) = Self::term_to_atom_str(atom, subst) {
            let len = Term::Number(s.chars().count() as i64);
            let mut new_subst = subst.clone();
            if Unifier::unify(length, &len, &mut new_subst) {
                solutions.push(new_subst);
            }
        }
        Ok(())
    }

    pub(crate) fn handle_atom_concat(a: &Term, b: &Term, c: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let ra = Unifier::apply_substitution(a, subst);
        let rb = Unifier::apply_substitution(b, subst);
        let rc = Unifier::apply_substitution(c, subst);

        match (&ra, &rb) {
            (Term::Atom(sa), Term::Atom(sb)) => {
                // Both inputs known: concatenate and unify with C
                let result = Term::atom(format!("{}{}", sa, sb));
                let mut new_subst = subst.clone();
                if Unifier::unify(c, &result, &mut new_subst) {
                    solutions.push(new_subst);
                }
            }
            _ => {
                // If C is known, try to split it
                if let Term::Atom(sc) = &rc {
                    for i in 0..=sc.chars().count() {
                        let (left, right): (String, String) = {
                            let chars: Vec<char> = sc.chars().collect();
                            (chars[..i].iter().collect(), chars[i..].iter().collect())
                        };
                        let mut new_subst = subst.clone();
                        if Unifier::unify(a, &Term::atom(left), &mut new_subst) &&
                           Unifier::unify(b, &Term::atom(right), &mut new_subst) {
                            solutions.push(new_subst);
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub(crate) fn handle_atom_chars(atom: &Term, chars_term: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let resolved = Unifier::apply_substitution(atom, subst);
        match &resolved {
            Term::Atom(s) => {
                let char_list: Vec<Term> = s.chars()
                    .map(|c| Term::atom(c.to_string()))
                    .collect();
                let list = Self::vec_to_list(char_list);
                let mut new_subst = subst.clone();
                if Unifier::unify(chars_term, &list, &mut new_subst) {
                    solutions.push(new_subst);
                }
            }
            _ => {
                // Reverse: chars -> atom
                let resolved_chars = Unifier::apply_substitution(chars_term, subst);
                if let Ok(char_terms) = Self::list_to_vec(&resolved_chars) {
                    let s: String = char_terms.iter().filter_map(|t| {
                        if let Term::Atom(c) = t { Some(c.as_str()) } else { None }
                    }).collect();
                    let atom_term = Term::atom(s);
                    let mut new_subst = subst.clone();
                    if Unifier::unify(atom, &atom_term, &mut new_subst) {
                        solutions.push(new_subst);
                    }
                }
            }
        }
        Ok(())
    }

    pub(crate) fn handle_atom_number(atom: &Term, number: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let resolved_atom = Unifier::apply_substitution(atom, subst);
        let resolved_num = Unifier::apply_substitution(number, subst);
        match (&resolved_atom, &resolved_num) {
            (Term::Atom(s), _) => {
                if let Ok(n) = s.parse::<i64>() {
                    let mut new_subst = subst.clone();
                    if Unifier::unify(number, &Term::Number(n), &mut new_subst) {
                        solutions.push(new_subst);
                    }
                }
            }
            (_, Term::Number(n)) => {
                let mut new_subst = subst.clone();
                if Unifier::unify(atom, &Term::atom(n.to_string()), &mut new_subst) {
                    solutions.push(new_subst);
                }
            }
            _ => {}
        }
        Ok(())
    }

    pub(crate) fn handle_sub_atom(atom_term: &Term, before: &Term, length: &Term, after: &Term, sub: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let resolved = Unifier::apply_substitution(atom_term, subst);
        let atom_str = match &resolved {
            Term::Atom(s) => s.to_string(),
            _ => return Ok(()),
        };
        let chars: Vec<char> = atom_str.chars().collect();
        let atom_len = chars.len();

        for b in 0..=atom_len {
            for l in 0..=(atom_len - b) {
                let a = atom_len - b - l;
                let substring: String = chars[b..b + l].iter().collect();

                let mut new_subst = subst.clone();
                if Unifier::unify(before, &Term::Number(b as i64), &mut new_subst) &&
                   Unifier::unify(length, &Term::Number(l as i64), &mut new_subst) &&
                   Unifier::unify(after, &Term::Number(a as i64), &mut new_subst) &&
                   Unifier::unify(sub, &Term::atom(substring), &mut new_subst) {
                    solutions.push(new_subst);
                }
            }
        }
        Ok(())
    }

    pub(crate) fn handle_number_chars(number: &Term, chars_term: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let resolved = Unifier::apply_substitution(number, subst);
        match &resolved {
            Term::Number(n) => {
                let char_list: Vec<Term> = n.to_string().chars()
                    .map(|c| Term::atom(c.to_string()))
                    .collect();
                let list = Self::vec_to_list(char_list);
                let mut new_subst = subst.clone();
                if Unifier::unify(chars_term, &list, &mut new_subst) {
                    solutions.push(new_subst);
                }
            }
            _ => {
                let resolved_chars = Unifier::apply_substitution(chars_term, subst);
                if let Ok(char_terms) = Self::list_to_vec(&resolved_chars) {
                    let s: String = char_terms.iter().filter_map(|t| {
                        if let Term::Atom(c) = t { Some(c.as_str()) } else { None }
                    }).collect();
                    if let Ok(n) = s.parse::<i64>() {
                        let mut new_subst = subst.clone();
                        if Unifier::unify(number, &Term::Number(n), &mut new_subst) {
                            solutions.push(new_subst);
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub(crate) fn handle_number_codes(number: &Term, codes_term: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let resolved = Unifier::apply_substitution(number, subst);
        match &resolved {
            Term::Number(n) => {
                let code_list: Vec<Term> = n.to_string().chars()
                    .map(|c| Term::Number(c as i64))
                    .collect();
                let list = Self::vec_to_list(code_list);
                let mut new_subst = subst.clone();
                if Unifier::unify(codes_term, &list, &mut new_subst) {
                    solutions.push(new_subst);
                }
            }
            _ => {}
        }
        Ok(())
    }

    pub(crate) fn handle_char_code(char_term: &Term, code_term: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let resolved_char = Unifier::apply_substitution(char_term, subst);
        let resolved_code = Unifier::apply_substitution(code_term, subst);
        match (&resolved_char, &resolved_code) {
            (Term::Atom(s), _) if s.chars().count() == 1 => {
                let code = Term::Number(s.chars().next().unwrap() as i64);
                let mut new_subst = subst.clone();
                if Unifier::unify(code_term, &code, &mut new_subst) {
                    solutions.push(new_subst);
                }
            }
            (_, Term::Number(n)) => {
                if let Some(c) = char::from_u32(*n as u32) {
                    let atom = Term::atom(c.to_string());
                    let mut new_subst = subst.clone();
                    if Unifier::unify(char_term, &atom, &mut new_subst) {
                        solutions.push(new_subst);
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    // --- format/3 ---

    pub(crate) fn handle_format(dest: &Term, fmt: &Term, args: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let resolved_fmt = Unifier::apply_substitution(fmt, subst);
        let resolved_args = Unifier::apply_substitution(args, subst);

        let fmt_str = match &resolved_fmt {
            Term::Atom(s) => s.to_string(),
            _ => return Ok(()),
        };

        let arg_list = Self::list_to_vec(&resolved_args)?;

        // Process ~w, ~a, ~d, ~q placeholders
        let mut result = String::new();
        let mut arg_idx = 0;
        let mut chars = fmt_str.chars().peekable();
        while let Some(c) = chars.next() {
            if c == '~' {
                if let Some(&next) = chars.peek() {
                    match next {
                        'w' | 'a' | 'd' | 'q' | 'p' => {
                            chars.next();
                            if arg_idx < arg_list.len() {
                                let resolved_arg = Unifier::apply_substitution(&arg_list[arg_idx], subst);
                                result.push_str(&format!("{}", resolved_arg));
                                arg_idx += 1;
                            }
                        }
                        '~' => { chars.next(); result.push('~'); }
                        'n' => { chars.next(); result.push('\n'); }
                        _ => result.push(c),
                    }
                }
            } else {
                result.push(c);
            }
        }

        let resolved_dest = Unifier::apply_substitution(dest, subst);
        match &resolved_dest {
            Term::Compound(name, dest_args) if name == "atom" && dest_args.len() == 1 => {
                let result_atom = Term::atom(result);
                let mut new_subst = subst.clone();
                if Unifier::unify(&dest_args[0], &result_atom, &mut new_subst) {
                    solutions.push(new_subst);
                }
            }
            _ => {
                // Output to console
                print!("{}", result);
                solutions.push(subst.clone());
            }
        }
        Ok(())
    }

    // --- Functor inspection ---

    pub(crate) fn handle_functor(term: &Term, name: &Term, arity: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let resolved = Unifier::apply_substitution(term, subst);
        match &resolved {
            Term::Atom(a) => {
                let mut new_subst = subst.clone();
                if Unifier::unify(name, &Term::Atom(a.clone()), &mut new_subst) &&
                   Unifier::unify(arity, &Term::Number(0), &mut new_subst) {
                    solutions.push(new_subst);
                }
            }
            Term::Number(n) => {
                let mut new_subst = subst.clone();
                if Unifier::unify(name, &Term::Number(*n), &mut new_subst) &&
                   Unifier::unify(arity, &Term::Number(0), &mut new_subst) {
                    solutions.push(new_subst);
                }
            }
            Term::Compound(f, args) => {
                let mut new_subst = subst.clone();
                if Unifier::unify(name, &Term::Atom(f.clone()), &mut new_subst) &&
                   Unifier::unify(arity, &Term::Number(args.len() as i64), &mut new_subst) {
                    solutions.push(new_subst);
                }
            }
            _ => {}
        }
        Ok(())
    }

    pub(crate) fn handle_arg(n: &Term, term: &Term, arg: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let resolved_n = Unifier::apply_substitution(n, subst);
        let resolved_term = Unifier::apply_substitution(term, subst);

        if let (Term::Number(idx), Term::Compound(_, args)) = (&resolved_n, &resolved_term) {
            let idx0 = (*idx - 1) as usize; // arg/3 is 1-based
            if idx0 < args.len() {
                let mut new_subst = subst.clone();
                if Unifier::unify(arg, &args[idx0], &mut new_subst) {
                    solutions.push(new_subst);
                }
            }
        }
        Ok(())
    }

    /// =.. (univ): Term =.. [Functor | Args]
    pub(crate) fn handle_univ(term: &Term, list: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        let resolved_term = Unifier::apply_substitution(term, subst);
        let resolved_list = Unifier::apply_substitution(list, subst);

        match &resolved_term {
            Term::Compound(f, args) => {
                let mut elems = vec![Term::Atom(f.clone())];
                elems.extend(args.iter().cloned());
                let univ_list = Self::vec_to_list(elems);
                let mut new_subst = subst.clone();
                if Unifier::unify(list, &univ_list, &mut new_subst) {
                    solutions.push(new_subst);
                }
            }
            Term::Atom(a) => {
                let univ_list = Self::vec_to_list(vec![Term::Atom(a.clone())]);
                let mut new_subst = subst.clone();
                if Unifier::unify(list, &univ_list, &mut new_subst) {
                    solutions.push(new_subst);
                }
            }
            Term::Number(n) => {
                let univ_list = Self::vec_to_list(vec![Term::Number(*n)]);
                let mut new_subst = subst.clone();
                if Unifier::unify(list, &univ_list, &mut new_subst) {
                    solutions.push(new_subst);
                }
            }
            _ => {
                // Reverse: list -> term
                if let Ok(elems) = Self::list_to_vec(&resolved_list) {
                    if !elems.is_empty() {
                        if let Term::Atom(f) = &elems[0] {
                            let result = if elems.len() == 1 {
                                Term::Atom(f.clone())
                            } else {
                                Term::compound(f.clone(), elems[1..].to_vec())
                            };
                            let mut new_subst = subst.clone();
                            if Unifier::unify(term, &result, &mut new_subst) {
                                solutions.push(new_subst);
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub(crate) fn handle_copy_term(original: &Term, copy: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) {
        let resolved = Unifier::apply_substitution(original, subst);
        // Rename all variables in the resolved term
        let mut counter = subst.len();
        fn rename_vars(term: &Term, counter: &mut usize) -> Term {
            match term {
                Term::Variable(_) => {
                    *counter += 1;
                    Term::var(format!("_Copy{}", counter))
                }
                Term::Compound(f, args) => {
                    let new_args = args.iter().map(|a| rename_vars(a, counter)).collect();
                    Term::compound(f.clone(), new_args)
                }
                other => other.clone(),
            }
        }
        let renamed = rename_vars(&resolved, &mut counter);
        let mut new_subst = subst.clone();
        if Unifier::unify(copy, &renamed, &mut new_subst) {
            solutions.push(new_subst);
        }
    }

    pub(crate) fn handle_writeln(term: &Term, subst: &mut Substitution, solutions: &mut Vec<Substitution>) {
        let resolved = Unifier::apply_substitution(term, subst);
        println!("{}", resolved);
        solutions.push(subst.clone());
    }

    /// Get a list of all available built-in predicates
    pub fn list_builtins() -> Vec<(String, usize, String)> {
        vec![
            // Arithmetic
            ("is".to_string(), 2, "Arithmetic evaluation".to_string()),
            ("=:=".to_string(), 2, "Arithmetic equality".to_string()),
            ("=\\=".to_string(), 2, "Arithmetic inequality".to_string()),
            (">".to_string(), 2, "Greater than".to_string()),
            ("<".to_string(), 2, "Less than".to_string()),
            (">=".to_string(), 2, "Greater than or equal".to_string()),
            ("=<".to_string(), 2, "Less than or equal".to_string()),
            
            // Unification
            ("=".to_string(), 2, "Unification".to_string()),
            ("\\=".to_string(), 2, "Non-unification".to_string()),
            
            // Type checking
            ("var".to_string(), 1, "Test if term is variable".to_string()),
            ("nonvar".to_string(), 1, "Test if term is not variable".to_string()),
            ("atom".to_string(), 1, "Test if term is atom".to_string()),
            ("number".to_string(), 1, "Test if term is number".to_string()),
            ("compound".to_string(), 1, "Test if term is compound".to_string()),
            
            // List operations
            ("append".to_string(), 3, "List concatenation".to_string()),
            ("member".to_string(), 2, "List membership".to_string()),
            ("length".to_string(), 2, "List length".to_string()),
            
            // Control
            ("true".to_string(), 0, "Always succeeds".to_string()),
            ("fail".to_string(), 0, "Always fails".to_string()),
            ("!".to_string(), 0, "Cut (prevents backtracking)".to_string()),
            
            // I/O
            ("write".to_string(), 1, "Write term to output".to_string()),
            ("nl".to_string(), 0, "Write newline".to_string()),
        ]
    }
}

// Link to the test module
#[cfg(test)]
#[path = "builtins_tests.rs"]
mod tests;