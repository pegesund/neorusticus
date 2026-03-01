// Copyright 2025 Jonas Forsman
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// https://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.

// Project name: neorusticus
// Filename: engine.rs
// Creator: Jonas Forsman

//! Main Prolog execution engine
//! 
//! This module provides the core Prolog execution engine that resolves queries
//! against a database of clauses. It includes stack overflow protection,
//! cut handling, variable renaming, and comprehensive error reporting.

use std::cell::Cell;
use std::collections::HashMap;
use std::fmt;
use crate::ast::{Term, PStr, Clause};
use crate::error::{ParseError, RuntimeError, ParseResult, RuntimeResult};
use crate::lexer::{Token, Tokenizer};
use crate::parser::Parser;
use crate::unification::{Unifier, Substitution};
use crate::builtins::BuiltinPredicates;

/// Execution context for tracking cut operations and stack depth
#[derive(Debug)]
pub struct ExecutionContext {
    cut_called: bool,
    cut_level: usize,
    stack_depth: usize,
    max_stack_depth: usize,
    current_predicate: String,
}

impl ExecutionContext {
    /// Create a new execution context with default settings
    pub fn new() -> Self {
        ExecutionContext {
            cut_called: false,
            cut_level: 0,
            stack_depth: 0,
            max_stack_depth: 10000, // High default for complex rule sets
            current_predicate: "unknown".to_string(),
        }
    }
    
    /// Create a new execution context with custom stack depth limit
    pub fn with_max_depth(max_depth: usize) -> Self {
        // Create default context and then customize the max depth
        // This ensures all other defaults are properly set
        let mut ctx = Self::new();
        ctx.max_stack_depth = max_depth;
        ctx
    }
    
    /// Enter a predicate call (increments stack depth)
    pub fn enter_predicate(&mut self, predicate: String) -> RuntimeResult<()> {
        // Increment depth FIRST to check against limit
        // This prevents off-by-one errors in stack overflow detection
        self.stack_depth += 1;
        self.current_predicate = predicate.clone();
        
        // Check stack depth immediately to prevent runaway recursion
        // We check AFTER incrementing to ensure we catch the overflow
        // at the right depth (e.g., max_depth=5 means 5 levels deep)
        if self.stack_depth > self.max_stack_depth {
            return Err(RuntimeError::StackOverflow {
                depth: self.stack_depth,
                predicate,
            });
        }
        
        Ok(())
    }
    
    /// Exit a predicate call (decrements stack depth)
    pub fn exit_predicate(&mut self) {
        // Guard against underflow - should never happen in correct usage
        // but provides safety against bugs
        if self.stack_depth > 0 {
            self.stack_depth -= 1;
        }
        // Note: We don't reset current_predicate as it may be useful
        // for debugging to know the last predicate even after exit
    }
    
    /// Set the cut flag (prevents backtracking)
    pub fn cut(&mut self) {
        // Cut is a Prolog operation that commits to the current choice
        // Once set, the engine won't try alternative clauses
        self.cut_called = true;
    }
    
    /// Check if cut has been called
    pub fn is_cut_called(&self) -> bool {
        self.cut_called
    }
    
    /// Reset the cut flag
    pub fn reset_cut(&mut self) {
        // Used when entering a new branch of execution where
        // the previous cut should not apply
        self.cut_called = false;
    }
    
    /// Set the cut level for nested cuts
    pub fn set_cut_level(&mut self, level: usize) {
        // Cut levels help manage nested cuts in complex rule structures
        // Higher levels represent deeper nesting
        self.cut_level = level;
    }
    
    /// Get the current cut level
    pub fn get_cut_level(&self) -> usize {
        self.cut_level
    }
    
    /// Get the current stack depth
    pub fn get_stack_depth(&self) -> usize {
        self.stack_depth
    }
    
    /// Get the current predicate name
    pub fn get_current_predicate(&self) -> &str {
        &self.current_predicate
    }
    
    /// Get the maximum allowed stack depth
    pub fn get_max_stack_depth(&self) -> usize {
        self.max_stack_depth
    }
    
    /// Set the maximum allowed stack depth
    pub fn set_max_stack_depth(&mut self, max_depth: usize) {
        // Allows runtime adjustment of stack limits
        // Useful for different query complexity requirements
        self.max_stack_depth = max_depth;
    }
}

/// Statistics about the Prolog engine state
#[derive(Debug, Clone)]
pub struct EngineStats {
    pub clause_count: usize,
    pub variable_counter: usize,
    pub max_solutions: usize,
    pub max_stack_depth: usize,
    pub queries_executed: usize,
    pub predicates_defined: HashMap<String, usize>, // functor/arity -> count
}

impl EngineStats {
    /// Create new empty statistics
    pub fn new() -> Self {
        EngineStats {
            clause_count: 0,
            variable_counter: 0,
            max_solutions: 100,
            max_stack_depth: 100,
            queries_executed: 0,
            predicates_defined: HashMap::new(),
        }
    }
    
    /// Update predicate count when a clause is added
    pub fn add_predicate(&mut self, functor: &str, arity: usize) {
        // Create a key in Prolog notation: functor/arity (e.g., "parent/2")
        // This is the standard way to identify predicates in Prolog
        let key = format!("{}/{}", functor, arity);
        
        // Use entry API to either increment existing count or insert 1
        // This efficiently handles both new and existing predicates
        *self.predicates_defined.entry(key).or_insert(0) += 1;
    }
    
    /// Get the number of different predicates defined
    pub fn predicate_count(&self) -> usize {
        // Each key in the HashMap represents a unique predicate signature
        // e.g., parent/2 and parent/3 are counted as different predicates
        self.predicates_defined.len()
    }
    
    /// Get the most frequently defined predicate
    pub fn most_common_predicate(&self) -> Option<(String, usize)> {
        // Find the predicate with the maximum number of clauses
        // This helps identify which predicates have the most rules/facts
        self.predicates_defined.iter()
            .max_by_key(|(_, count)| *count)  // Compare by clause count
            .map(|(name, count)| (name.clone(), *count))  // Clone to return owned data
    }
}

impl fmt::Display for EngineStats {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        writeln!(f, "Engine Statistics:")?;
        writeln!(f, "  Total clauses: {}", self.clause_count)?;
        writeln!(f, "  Unique predicates: {}", self.predicate_count())?;
        writeln!(f, "  Variables created: {}", self.variable_counter)?;
        writeln!(f, "  Queries executed: {}", self.queries_executed)?;
        writeln!(f, "  Max solutions limit: {}", self.max_solutions)?;
        writeln!(f, "  Max stack depth: {}", self.max_stack_depth)?;
        
        if let Some((pred, count)) = self.most_common_predicate() {
            writeln!(f, "  Most common predicate: {} ({} clauses)", pred, count)?;
        }
        
        Ok(())
    }
}

/// Custom predicate callback type.
/// Takes the arguments (already resolved through substitution) and the current substitution.
/// Returns a Vec of substitutions representing each successful result.
pub type CustomPredicate = Box<dyn Fn(&[Term], &Substitution) -> Vec<Substitution>>;

/// Profiling counters for performance analysis
#[derive(Debug)]
pub struct ProfilingCounters {
    pub rename_calls: Cell<u64>,
    pub goals_processed: Cell<u64>,
    pub clause_attempts: Cell<u64>,
    pub subst_clones: Cell<u64>,
    pub builtin_calls: Cell<u64>,
    pub custom_calls: Cell<u64>,
}

impl ProfilingCounters {
    pub fn new() -> Self {
        Self {
            rename_calls: Cell::new(0),
            goals_processed: Cell::new(0),
            clause_attempts: Cell::new(0),
            subst_clones: Cell::new(0),
            builtin_calls: Cell::new(0),
            custom_calls: Cell::new(0),
        }
    }

    pub fn reset(&self) {
        self.rename_calls.set(0);
        self.goals_processed.set(0);
        self.clause_attempts.set(0);
        self.subst_clones.set(0);
        self.builtin_calls.set(0);
        self.custom_calls.set(0);
    }

    pub fn print_summary(&self) {
        eprintln!("  Profiling:");
        eprintln!("    goals: {}, clause_attempts: {}, renames: {}, subst_clones: {}",
            self.goals_processed.get(), self.clause_attempts.get(),
            self.rename_calls.get(), self.subst_clones.get());
        eprintln!("    builtins: {}, custom: {}",
            self.builtin_calls.get(), self.custom_calls.get());
    }
}

/// Main Prolog execution engine
pub struct PrologEngine {
    clauses: Vec<Clause>,
    /// Index from (functor, arity) to indices in `clauses` for fast lookup
    clause_index: HashMap<(String, usize), Vec<usize>>,
    /// Counter for generating unique variable names (interior mutability for &self access)
    variable_counter: Cell<usize>,
    /// Max solutions per query (interior mutability for findall)
    max_solutions: Cell<usize>,
    stats: EngineStats,
    /// Custom predicates registered by the host application.
    /// Key is (functor, arity). Checked before the clause database.
    custom_predicates: HashMap<(String, usize), CustomPredicate>,
    /// Profiling counters
    pub profiling: ProfilingCounters,
}

impl PrologEngine {
    /// Create a new Prolog engine with default settings
    pub fn new() -> Self {
        PrologEngine {
            clauses: Vec::new(),
            clause_index: HashMap::new(),
            variable_counter: Cell::new(0),
            max_solutions: Cell::new(100),
            stats: EngineStats::new(),
            custom_predicates: HashMap::new(),
            profiling: ProfilingCounters::new(),
        }
    }
    
    /// Create a new Prolog engine with custom limits
    pub fn with_limits(max_solutions: usize) -> Self {
        let mut engine = Self::new();
        engine.max_solutions.set(max_solutions);
        engine.stats.max_solutions = max_solutions;
        engine
    }
    
    /// Create a new Prolog engine with full customization
    pub fn with_config(max_solutions: usize, max_stack_depth: usize) -> Self {
        let mut engine = Self::with_limits(max_solutions);
        engine.stats.max_stack_depth = max_stack_depth;
        engine
    }
    
    /// Parse and add a clause from a string
    pub fn parse_and_add(&mut self, input: &str) -> ParseResult<()> {
        // Step 1: Tokenize the input string into a sequence of tokens
        let mut tokenizer = Tokenizer::new(input);
        let tokens = tokenizer.tokenize().map_err(|e| {
            // Log tokenization errors for debugging
            eprintln!("Tokenization error: {}", e);
            e
        })?;
        
        // Step 2: Parse the tokens into a clause (fact or rule)
        let mut parser = Parser::new(tokens);
        let clause = parser.parse_clause().map_err(|e| {
            eprintln!("Parse error in clause: {}", e);
            e
        })?;
        
        // Step 3: Ensure the clause ends with a dot (Prolog convention)
        // Clauses (facts and rules) MUST end with '.'
        parser.expect(Token::Dot).map_err(|e| {
            eprintln!("Expected '.' at end of clause: {}", e);
            e
        })?;
        
        // Step 4: Update statistics with the new predicate information
        // This tracks what predicates are defined and how many clauses each has
        if let Some((functor, arity)) = clause.head_functor_arity() {
            self.stats.add_predicate(functor, arity);
        }
        
        // Step 5: Add the parsed clause to the database
        self.add_clause(clause);
        Ok(())
    }
    
    /// Parse and execute a query from a string
    pub fn parse_query(&mut self, input: &str) -> Result<Vec<Substitution>, Box<dyn std::error::Error>> {
        // Step 1: Tokenize the query string
        let mut tokenizer = Tokenizer::new(input);
        let tokens = tokenizer.tokenize()?;
        let mut parser = Parser::new(tokens);
        
        // Step 2: Parse the query as a list of goals (comma-separated terms)
        let goals = parser.parse_query()?;
        
        // Step 3: Queries MUST end with '?' 
        // A dot '.' indicates a clause/fact to be added, not a query
        if *parser.current_token() == Token::Question {
            parser.advance();
        } else if *parser.current_token() == Token::Dot {
            return Err(Box::new(ParseError::InvalidSyntax {
                message: "Queries must end with '?', not '.'. Use '.' only for facts and rules.".to_string(),
                position: parser.current_position(),
                suggestion: Some("Change the '.' to '?' to execute as a query, or use parse_and_add() to add as a clause".to_string()),
            }));
        } else {
            parser.expect(Token::Question)?;
        }
        
        // Step 4: Track query execution in statistics
        self.stats.queries_executed += 1;
        
        // Step 5: Execute the query and return solutions
        // Box the error for uniform error type across parse and runtime errors
        self.query(goals).map_err(|e| Box::new(e) as Box<dyn std::error::Error>)
    }
    
    /// Parse a single term from a string (useful for testing)
    pub fn parse_term(input: &str) -> ParseResult<Term> {
        // Static method for parsing a term without needing an engine instance
        // Useful for unit tests and REPL interactions
        let mut tokenizer = Tokenizer::new(input);
        let tokens = tokenizer.tokenize()?;
        let mut parser = Parser::new(tokens);
        
        parser.parse_expression()
    }
    
    /// Add a clause to the database
    pub fn add_clause(&mut self, clause: Clause) {
        // Update the clause count for statistics
        self.stats.clause_count += 1;
        let idx = self.clauses.len();
        // Build index entry by functor/arity
        let key = match &clause.head {
            Term::Compound(functor, args) => (functor.to_string(), args.len()),
            Term::Atom(functor) => (functor.to_string(), 0),
            _ => ("_".to_string(), 0),
        };
        self.clause_index.entry(key).or_default().push(idx);
        // Add to the clause vector (acts as our knowledge base)
        self.clauses.push(clause);
    }
    
    /// Add a fact (clause with no body)
    /// Facts must be ground (contain no variables)
    pub fn add_fact(&mut self, head: Term) {
        // Create a fact from the head term
        let clause = Clause::fact(head);
        
        // Update predicate statistics if the head has a valid functor
        if let Some((functor, arity)) = clause.head_functor_arity() {
            self.stats.add_predicate(functor, arity);
        }
        
        // Add the fact to the database
        self.add_clause(clause);
    }
    
    /// Add a rule (clause with body)
    pub fn add_rule(&mut self, head: Term, body: Vec<Term>) {
        // Create a rule from head and body terms
        let clause = Clause::rule(head, body);
        
        // Update predicate statistics
        if let Some((functor, arity)) = clause.head_functor_arity() {
            self.stats.add_predicate(functor, arity);
        }
        
        // Add the rule to the database
        self.add_clause(clause);
    }
    
    /// Register a custom predicate implemented in Rust.
    ///
    /// Custom predicates are checked BEFORE the clause database, providing
    /// a fast path for predicates with many facts (e.g., compound_pair/3
    /// with 97K entries backed by a HashMap).
    pub fn register_custom_predicate<F>(&mut self, functor: &str, arity: usize, handler: F)
    where
        F: Fn(&[Term], &Substitution) -> Vec<Substitution> + 'static,
    {
        self.custom_predicates.insert(
            (functor.to_string(), arity),
            Box::new(handler),
        );
    }

    /// Get all clauses in the database
    pub fn get_clauses(&self) -> &[Clause] {
        &self.clauses
    }
    
    /// Clear all clauses from the database
    pub fn clear(&mut self) {
        // Remove all clauses from the knowledge base
        self.clauses.clear();
        
        // Reset statistics but preserve the configured limits
        // We keep max_solutions as it's a configuration, not a statistic
        self.stats = EngineStats::new();
        self.stats.max_solutions = self.max_solutions.get();

        // Reset the variable counter used for renaming
        self.variable_counter.set(0);
    }
    
    /// Rename variables in a clause to avoid conflicts
    fn rename_clause_variables(&self, clause: &Clause) -> Clause {
        self.profiling.rename_calls.set(self.profiling.rename_calls.get() + 1);
        let mut var_map: HashMap<PStr, PStr> = HashMap::new();
        let mut counter = self.variable_counter.get();

        // Returns Some(new_term) if any variable was renamed, None if term is ground.
        fn rename_term_opt(term: &Term, var_map: &mut HashMap<PStr, PStr>, counter: &mut usize) -> Option<Term> {
            match term {
                Term::Variable(var) => {
                    if let Some(new_var) = var_map.get(var.as_str()) {
                        Some(Term::var(new_var.clone()))
                    } else {
                        let new_var: PStr = format!("_G{}", counter).into();
                        *counter += 1;
                        var_map.insert(var.clone(), new_var.clone());
                        Some(Term::var(new_var))
                    }
                }
                Term::Compound(functor, args) => {
                    // Find first changed argument — only allocate if something changed
                    for (i, arg) in args.iter().enumerate() {
                        if let Some(new_arg) = rename_term_opt(arg, var_map, counter) {
                            let mut new_args = Vec::with_capacity(args.len());
                            for j in 0..i {
                                new_args.push(args[j].clone()); // O(1) with Rc for ground sub-terms
                            }
                            new_args.push(new_arg);
                            for j in (i + 1)..args.len() {
                                new_args.push(rename_term_opt(&args[j], var_map, counter)
                                    .unwrap_or_else(|| args[j].clone()));
                            }
                            return Some(Term::compound(functor.clone(), new_args));
                        }
                    }
                    None // No variables found — caller reuses original
                }
                _ => None, // Atoms and numbers are ground
            }
        }

        let new_head = rename_term_opt(&clause.head, &mut var_map, &mut counter)
            .unwrap_or_else(|| clause.head.clone());

        let new_body: Vec<Term> = clause.body.iter()
            .map(|goal| rename_term_opt(goal, &mut var_map, &mut counter)
                .unwrap_or_else(|| goal.clone()))
            .collect();

        self.variable_counter.set(counter);

        Clause { head: new_head, body: new_body }
    }
    
    /// Query the database with a list of goals
    pub fn query(&mut self, goals: Vec<Term>) -> RuntimeResult<Vec<Substitution>> {
        // Initialize the solution collector
        let mut solutions = Vec::new();
        
        // Create execution context with configured stack depth limit
        let mut context = ExecutionContext::with_max_depth(self.stats.max_stack_depth);
        
        // Start with empty substitution (no variables bound yet)
        let initial_subst = HashMap::new();
        
        // Apply substitutions to goals to ensure they're properly grounded
        // This handles cases where goals might already contain some substitutions
        let substituted_goals: Vec<Term> = goals.iter()
            .map(|goal| Unifier::apply_substitution(goal, &initial_subst))
            .collect();
        
        // Start the recursive goal solving process
        self.solve_goals_with_cut(substituted_goals, initial_subst, &mut context, &mut solutions)?;
        Ok(solutions)
    }
    
    /// Recursive goal solving with cut handling
    fn solve_goals_with_cut(&self, goals: Vec<Term>, subst: Substitution,
                           context: &mut ExecutionContext, solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        self.profiling.goals_processed.set(self.profiling.goals_processed.get() + 1);
        // Check solution limit to prevent runaway queries
        // This protects against infinite or very large result sets
        if solutions.len() >= self.max_solutions.get() {
            return Err(RuntimeError::ArithmeticError {
                operation: "query".to_string(),
                operands: vec![],
                reason: format!("Too many solutions (limit: {})", self.max_solutions.get()),
            });
        }
        
        // Base case: all goals solved successfully
        if goals.is_empty() {
            // We have a complete solution - add the current substitution
            solutions.push(subst);
            return Ok(());
        }
        
        // Process the first goal in the list
        let current_goal = &goals[0];
        let remaining_goals = goals[1..].to_vec();

        // Fast stack depth check - only format predicate name on overflow
        context.stack_depth += 1;
        if context.stack_depth > context.max_stack_depth {
            let predicate_name = match current_goal {
                Term::Compound(functor, args) => format!("{}/{}", functor, args.len()),
                Term::Atom(functor) => format!("{}/0", functor),
                _ => "unknown".to_string(),
            };
            context.stack_depth -= 1;
            return Err(RuntimeError::StackOverflow {
                depth: context.stack_depth + 1,
                predicate: predicate_name,
            });
        }

        // Delegate to internal method for actual goal solving
        let result = self.solve_goal_internal(current_goal, remaining_goals, subst, context, solutions);

        // Always exit the predicate, even if solving failed
        context.stack_depth -= 1;
        result
    }
    
    /// Build a Prolog list term from a Vec of terms.
    /// `[a, b, c]` becomes `.(a, .(b, .(c, [])))`
    fn terms_to_list(terms: Vec<Term>) -> Term {
        let mut list = Term::atom("[]");
        for term in terms.into_iter().rev() {
            list = Term::compound(".", vec![term, list]);
        }
        list
    }

    /// Internal goal solving to ensure consistent stack tracking
    fn solve_goal_internal(&self, current_goal: &Term, remaining_goals: Vec<Term>,
                          subst: Substitution, context: &mut ExecutionContext,
                          solutions: &mut Vec<Substitution>) -> RuntimeResult<()> {
        // Handle special control flow constructs before builtins/clause-db
        match current_goal {
            // Conjunction: ,(A, B) — solve A then B
            Term::Compound(name, args) if name == "," && args.len() == 2 => {
                let mut new_goals = vec![args[0].clone(), args[1].clone()];
                new_goals.extend(remaining_goals);
                let substituted: Vec<Term> = new_goals.iter()
                    .map(|g| Unifier::apply_substitution(g, &subst))
                    .collect();
                return self.solve_goals_with_cut(substituted, subst, context, solutions);
            }

            // Disjunction: ;(A, B)
            // Special case: ;(->(Cond, Then), Else) is if-then-else
            Term::Compound(name, args) if name == ";" && args.len() == 2 => {
                if let Term::Compound(arrow, if_args) = &args[0] {
                    if arrow == "->" && if_args.len() == 2 {
                        // If-then-else: (Cond -> Then ; Else)
                        let cond = &if_args[0];
                        let then_branch = &if_args[1];
                        let else_branch = &args[1];

                        let cond_applied = Unifier::apply_substitution(cond, &subst);
                        let mut cond_solutions = Vec::new();

                        // Save and isolate cut state for condition
                        let saved_cut = context.is_cut_called();
                        context.reset_cut();
                        let _ = self.solve_goals_with_cut(
                            vec![cond_applied], subst.clone(), context, &mut cond_solutions);
                        context.reset_cut();
                        if saved_cut { context.cut(); }

                        if let Some(cond_sub) = cond_solutions.into_iter().next() {
                            // Condition succeeded — commit to Then branch
                            let then_applied = Unifier::apply_substitution(then_branch, &cond_sub);
                            let mut goals = vec![then_applied];
                            goals.extend(remaining_goals.iter()
                                .map(|g| Unifier::apply_substitution(g, &cond_sub)));
                            self.solve_goals_with_cut(goals, cond_sub, context, solutions)?;
                        } else {
                            // Condition failed — run Else branch
                            let else_applied = Unifier::apply_substitution(else_branch, &subst);
                            let mut goals = vec![else_applied];
                            goals.extend(remaining_goals.iter()
                                .map(|g| Unifier::apply_substitution(g, &subst)));
                            self.solve_goals_with_cut(goals, subst, context, solutions)?;
                        }
                        return Ok(());
                    }
                }

                // Plain disjunction: try left branch, then right branch
                let left = Unifier::apply_substitution(&args[0], &subst);
                let mut left_goals = vec![left];
                left_goals.extend(remaining_goals.iter()
                    .map(|g| Unifier::apply_substitution(g, &subst)));
                self.solve_goals_with_cut(
                    left_goals, subst.clone(), context, solutions)?;

                if !context.is_cut_called() {
                    let right = Unifier::apply_substitution(&args[1], &subst);
                    let mut right_goals = vec![right];
                    right_goals.extend(remaining_goals.iter()
                        .map(|g| Unifier::apply_substitution(g, &subst)));
                    self.solve_goals_with_cut(right_goals, subst, context, solutions)?;
                }
                return Ok(());
            }

            // If-then without else: ->(Cond, Then)
            Term::Compound(name, args) if name == "->" && args.len() == 2 => {
                let cond = &args[0];
                let then_branch = &args[1];

                let cond_applied = Unifier::apply_substitution(cond, &subst);
                let mut cond_solutions = Vec::new();

                let saved_cut = context.is_cut_called();
                context.reset_cut();
                let _ = self.solve_goals_with_cut(
                    vec![cond_applied], subst.clone(), context, &mut cond_solutions);
                context.reset_cut();
                if saved_cut { context.cut(); }

                if let Some(cond_sub) = cond_solutions.into_iter().next() {
                    let then_applied = Unifier::apply_substitution(then_branch, &cond_sub);
                    let mut goals = vec![then_applied];
                    goals.extend(remaining_goals.iter()
                        .map(|g| Unifier::apply_substitution(g, &cond_sub)));
                    self.solve_goals_with_cut(goals, cond_sub, context, solutions)?;
                }
                return Ok(());
            }

            // Negation-as-failure: \+(Goal)
            Term::Compound(name, args) if name == "\\+" && args.len() == 1 => {
                let goal = Unifier::apply_substitution(&args[0], &subst);
                let mut naf_solutions = Vec::new();

                let saved_cut = context.is_cut_called();
                context.reset_cut();
                let result = self.solve_goals_with_cut(
                    vec![goal], subst.clone(), context, &mut naf_solutions);
                context.reset_cut();
                if saved_cut { context.cut(); }

                let succeeded = result.is_ok() && !naf_solutions.is_empty();

                if !succeeded {
                    // Goal failed → \+ succeeds. Continue with remaining goals.
                    let substituted: Vec<Term> = remaining_goals.iter()
                        .map(|g| Unifier::apply_substitution(g, &subst))
                        .collect();
                    self.solve_goals_with_cut(substituted, subst, context, solutions)?;
                }
                return Ok(());
            }

            // findall(Template, Goal, Bag)
            Term::Compound(name, args) if name == "findall" && args.len() == 3 => {
                let template = &args[0];
                let goal = &args[1];
                let bag = &args[2];

                let applied_goal = Unifier::apply_substitution(goal, &subst);
                let mut findall_solutions = Vec::new();

                let saved_cut = context.is_cut_called();
                let old_max = self.max_solutions.get();
                self.max_solutions.set(10000); // High limit for findall
                context.reset_cut();
                // findall succeeds even if the goal fails; errors (including stack overflow) are caught
                let findall_result = self.solve_goals_with_cut(
                    vec![applied_goal], subst.clone(), context, &mut findall_solutions);
                if let Err(ref e) = findall_result {
                    eprintln!("[findall] error during execution: {:?}", e);
                }
                self.max_solutions.set(old_max);
                context.reset_cut();
                if saved_cut { context.cut(); }

                // Collect template instances for each solution
                let collected: Vec<Term> = findall_solutions.iter()
                    .map(|sol| Unifier::apply_substitution(template, sol))
                    .collect();

                let list = Self::terms_to_list(collected);

                // Unify Bag with the collected list
                let applied_bag = Unifier::apply_substitution(bag, &subst);
                let mut new_subst = subst;
                if Unifier::unify(&applied_bag, &list, &mut new_subst) {
                    let substituted: Vec<Term> = remaining_goals.iter()
                        .map(|g| Unifier::apply_substitution(g, &new_subst))
                        .collect();
                    self.solve_goals_with_cut(substituted, new_subst, context, solutions)?;
                }
                return Ok(());
            }

            _ => {} // Fall through to builtin/clause-db handling
        }

        // Check custom predicates first (fast path for large fact tables)
        let custom_key = match current_goal {
            Term::Compound(functor, args) => Some((functor.to_string(), args.len())),
            Term::Atom(functor) => Some((functor.to_string(), 0)),
            _ => None,
        };
        if let Some(ref key) = custom_key {
            if self.custom_predicates.contains_key(key) {
                self.profiling.custom_calls.set(self.profiling.custom_calls.get() + 1);
                let args: Vec<Term> = match current_goal {
                    Term::Compound(_, a) => a.iter()
                        .map(|t| Unifier::apply_substitution(t, &subst))
                        .collect(),
                    _ => vec![],
                };
                // We need to call the custom predicate through a raw pointer
                // to avoid borrow checker issues with &self and &mut self
                let handler_ptr = &*self.custom_predicates[key] as *const dyn Fn(&[Term], &Substitution) -> Vec<Substitution>;
                let custom_solutions = unsafe { (*handler_ptr)(&args, &subst) };
                for solution_subst in custom_solutions {
                    let substituted_goals: Vec<Term> = remaining_goals.iter()
                        .map(|goal| Unifier::apply_substitution(goal, &solution_subst))
                        .collect();
                    self.solve_goals_with_cut(substituted_goals, solution_subst, context, solutions)?;
                    if context.is_cut_called() { break; }
                }
                return Ok(());
            }
        }

        // Check if this is a built-in predicate
        // Built-ins are handled specially and don't search the clause database
        let is_builtin = match current_goal {
            Term::Compound(functor, args) => BuiltinPredicates::is_builtin(functor, args.len()),
            Term::Atom(functor) => BuiltinPredicates::is_builtin(functor, 0),
            _ => false,
        };
        
        if is_builtin {
            self.profiling.builtin_calls.set(self.profiling.builtin_calls.get() + 1);
            // Handle built-in predicate through the builtins module
            let mut builtin_solutions = Vec::new();
            let mut builtin_subst = subst.clone();
            
            // Execute the built-in, which may produce multiple solutions
            BuiltinPredicates::execute(current_goal, &mut builtin_subst, &mut builtin_solutions, context)?;
            
            // For each solution from the built-in, continue with remaining goals
            for solution_subst in builtin_solutions {
                // Apply the new substitution to remaining goals
                // This ensures variables bound by the built-in are propagated
                let substituted_goals: Vec<Term> = remaining_goals.iter()
                    .map(|goal| Unifier::apply_substitution(goal, &solution_subst))
                    .collect();
                
                // Recursively solve the remaining goals
                self.solve_goals_with_cut(substituted_goals, solution_subst, context, solutions)?;
                
                // If cut was called, stop trying more solutions
                // Cut prevents backtracking to alternative solutions
                if context.is_cut_called() {
                    break;
                }
            }
        } else {
            // User-defined predicate: search the clause database
            // Use index to find only matching functor/arity clauses
            let goal_key = match current_goal {
                Term::Compound(functor, args) => Some((functor.to_string(), args.len())),
                Term::Atom(functor) => Some((functor.to_string(), 0)),
                _ => None,
            };
            // Collect matching indices (cheap clone of Vec<usize>) instead of
            // cloning all matching Clause values. rename_clause_variables creates
            // new terms anyway, so the original clause only needs to be borrowed.
            let matching_indices: Vec<usize> = if let Some(ref key) = goal_key {
                if let Some(indices) = self.clause_index.get(key) {
                    indices.clone()
                } else {
                    Vec::new()
                }
            } else {
                (0..self.clauses.len()).collect()
            };

            // Try to unify with each matching clause
            for &idx in matching_indices.iter() {
                self.profiling.clause_attempts.set(self.profiling.clause_attempts.get() + 1);
                let renamed_clause = self.rename_clause_variables(&self.clauses[idx]);
                self.profiling.subst_clones.set(self.profiling.subst_clones.get() + 1);
                let mut new_subst = subst.clone();

                if Unifier::unify(current_goal, &renamed_clause.head, &mut new_subst) {
                    // Unification succeeded - the clause matches our goal

                    if renamed_clause.body.is_empty() {
                        // Fact (no body): continue directly with remaining goals
                        let substituted_remaining: Vec<Term> = remaining_goals.iter()
                            .map(|goal| Unifier::apply_substitution(goal, &new_subst))
                            .collect();
                        self.solve_goals_with_cut(substituted_remaining, new_subst, context, solutions)?;
                        if context.is_cut_called() {
                            break;
                        }
                    } else if remaining_goals.is_empty() {
                        // Rule with body, no remaining goals: solve body directly
                        // Still need cut scoping to prevent body cut from leaking
                        let body_goals: Vec<Term> = renamed_clause.body.iter()
                            .map(|goal| Unifier::apply_substitution(goal, &new_subst))
                            .collect();

                        let saved_cut = context.is_cut_called();
                        context.reset_cut();

                        self.solve_goals_with_cut(body_goals, new_subst, context, solutions)?;

                        let cut_in_body = context.is_cut_called();
                        context.reset_cut();
                        if saved_cut { context.cut(); }

                        if cut_in_body {
                            break;
                        }
                    } else {
                        // Rule with body and remaining goals: solve body separately
                        // This properly scopes cut — cut in the body only affects
                        // clause selection for THIS predicate, not the caller's choices
                        let body_goals: Vec<Term> = renamed_clause.body.iter()
                            .map(|goal| Unifier::apply_substitution(goal, &new_subst))
                            .collect();

                        let mut body_solutions = Vec::new();
                        let saved_cut = context.is_cut_called();
                        context.reset_cut();

                        self.solve_goals_with_cut(body_goals, new_subst, context, &mut body_solutions)?;

                        let cut_in_body = context.is_cut_called();

                        // Restore cut state — body's cut should not leak to caller
                        context.reset_cut();
                        if saved_cut { context.cut(); }

                        // For each body solution, continue with remaining goals
                        for body_subst in body_solutions {
                            let substituted_remaining: Vec<Term> = remaining_goals.iter()
                                .map(|goal| Unifier::apply_substitution(goal, &body_subst))
                                .collect();
                            self.solve_goals_with_cut(substituted_remaining, body_subst, context, solutions)?;
                            if context.is_cut_called() {
                                break;
                            }
                        }

                        // If cut was called in the clause body, commit to this clause
                        if cut_in_body {
                            break;
                        }

                        // If cut was called in remaining goals, propagate to caller
                        if context.is_cut_called() {
                            break;
                        }
                    }
                }
            }
        }
        
        Ok(())
    }
    
    /// Pretty print solutions with variable bindings
    pub fn print_solutions(&self, solutions: &[Substitution], original_vars: &[String]) {
        // Handle the case of no solutions (query failed)
        if solutions.is_empty() {
            println!("false.");
            return;
        }
        
        // Print each solution, separated by semicolons (Prolog convention)
        let mut printed_any = false;
        for solution in solutions.iter() {
            // Check if this solution contains any generated variables
            let mut has_generated_vars = false;
            for var in original_vars {
                if let Some(value) = solution.get(var.as_str()) {
                    let final_value = Unifier::apply_substitution(value, solution);
                    if let Term::Variable(v) = &final_value {
                        if v.starts_with("_G") {
                            has_generated_vars = true;
                            break;
                        }
                    }
                }
            }
            
            // Skip solutions with generated variables - they indicate an error
            if has_generated_vars {
                continue;
            }
            
            if printed_any {
                println!(" ;");  // Semicolon indicates alternative solutions
            }
            printed_any = true;
            
            // Collect variable bindings for this solution
            let mut bindings = Vec::new();
            for var in original_vars {
                if let Some(value) = solution.get(var.as_str()) {
                    // Apply substitution recursively to get the final value
                    // This resolves chains like X -> Y, Y -> 5 to X -> 5
                    let final_value = Unifier::apply_substitution(value, solution);
                    
                    // Double-check: never show generated variables
                    if let Term::Variable(v) = &final_value {
                        if v.starts_with("_G") {
                            // This should not happen after our filter above
                            panic!("Internal error: Generated variable {} in output", v);
                        }
                    }
                    
                    bindings.push(format!("{} = {}", var, final_value));
                }
            }
            
            // Print the bindings or "true" if no variables
            if bindings.is_empty() {
                print!("true");  // Query succeeded with no variable bindings
            } else {
                print!("{}", bindings.join(", "));
            }
        }
        
        if !printed_any {
            // All solutions had generated variables - this indicates an error
            println!("false.");
        } else {
            println!(".");  // End with a dot (Prolog convention)
        }
    }
    
    /// Print solutions in a more detailed format
    pub fn print_solutions_detailed(&self, solutions: &[Substitution], original_vars: &[String]) {
        // Handle no solutions case
        if solutions.is_empty() {
            println!("No solutions found.");
            return;
        }
        
        // Print header with solution count
        println!("Found {} solution(s):", solutions.len());
        
        // Print each solution with clear formatting
        for (i, solution) in solutions.iter().enumerate() {
            println!("Solution {}:", i + 1);
            
            let mut has_bindings = false;
            for var in original_vars {
                if let Some(value) = solution.get(var.as_str()) {
                    // Resolve the final value through substitution chains
                    let final_value = Unifier::apply_substitution(value, solution);
                    println!("  {} = {}", var, final_value);
                    has_bindings = true;
                }
            }
            
            // If no bindings, the query succeeded without binding variables
            if !has_bindings {
                println!("  true");
            }
        }
    }
    
    /// Enhanced error reporting
    pub fn print_error<E: std::error::Error>(&self, error: &E) {
        // Print the main error message
        eprintln!("Error: {}", error);
        
        // Print chain of causation if available
        // This helps debug complex errors with multiple causes
        let mut source = error.source();
        while let Some(err) = source {
            eprintln!("  Caused by: {}", err);
            source = err.source();
        }
    }
    
    /// Alternative method for boxed errors
    pub fn print_boxed_error(&self, error: &Box<dyn std::error::Error>) {
        // Same as print_error but for boxed error types
        // Useful when errors are type-erased
        eprintln!("Error: {}", error);
        
        // Print causation chain
        let mut source = error.source();
        while let Some(err) = source {
            eprintln!("  Caused by: {}", err);
            source = err.source();
        }
    }
    
    /// Get detailed statistics about the engine state
    pub fn get_stats(&self) -> &EngineStats {
        &self.stats
    }
    
    /// Get mutable statistics (for updating)
    pub fn get_stats_mut(&mut self) -> &mut EngineStats {
        &mut self.stats
    }
    
    /// Get the number of clauses in the database.
    pub fn clause_count(&self) -> usize {
        self.clauses.len()
    }

    /// Get the number of registered custom predicates.
    pub fn custom_predicate_count(&self) -> usize {
        self.custom_predicates.len()
    }

    /// Find clauses that match a given functor and arity
    pub fn find_clauses(&self, functor: &str, arity: usize) -> Vec<&Clause> {
        // Filter clauses to find those matching the given predicate signature
        // This is used for predicate lookup and debugging
        self.clauses.iter()
            .filter(|clause| {
                // Extract functor and arity from the clause head
                if let Some((clause_functor, clause_arity)) = clause.head_functor_arity() {
                    // Check if both functor name and arity match
                    clause_functor == functor && clause_arity == arity
                } else {
                    // Clause head doesn't have a valid functor (shouldn't happen normally)
                    false
                }
            })
            .collect()
    }
    
    /// Check if a predicate is defined in the database
    pub fn is_predicate_defined(&self, functor: &str, arity: usize) -> bool {
        // A predicate is defined if:
        // 1. There are user-defined clauses for it, OR
        // 2. It's a built-in predicate
        self.find_clauses(functor, arity).len() > 0 || BuiltinPredicates::is_builtin(functor, arity)
    }
    
    /// Get a list of all defined predicates
    pub fn list_predicates(&self) -> Vec<(String, usize, usize)> {
        // Create a map to count clauses per predicate
        let mut predicates = HashMap::new();
        
        // Count user-defined predicates
        for clause in &self.clauses {
            if let Some((functor, arity)) = clause.head_functor_arity() {
                // Create a key for the predicate (functor, arity pair)
                let key = (functor.to_string(), arity);
                // Increment the clause count for this predicate
                *predicates.entry(key).or_insert(0) += 1;
            }
        }
        
        // Convert to vector: (functor, arity, clause_count)
        // This format is useful for displaying predicate information
        predicates.into_iter()
            .map(|((functor, arity), count)| (functor, arity, count))
            .collect()
    }
    
    /// Get a list of all built-in predicates
    pub fn list_builtins(&self) -> Vec<(String, usize, String)> {
        // Delegate to the builtins module which maintains the list
        BuiltinPredicates::list_builtins()
    }
    
    /// Export the database as a string (useful for saving/loading)
    pub fn export_database(&self) -> String {
        // Convert each clause to its string representation with a dot
        // Join them with newlines to create a valid Prolog program
        self.clauses.iter()
            .map(|clause| format!("{}.", clause))
            .collect::<Vec<_>>()
            .join("\n")
    }
    
    /// Load a database from a string
    pub fn load_database(&mut self, input: &str) -> Vec<ParseError> {
        // Collect any parse errors encountered during loading
        let mut errors = Vec::new();
        
        // Process each line of the input
        for line in input.lines() {
            let line = line.trim();
            
            // Skip empty lines and comments (lines starting with %)
            if line.is_empty() || line.starts_with('%') {
                continue;
            }
            
            // Try to parse and add the clause, collecting any errors
            if let Err(e) = self.parse_and_add(line) {
                errors.push(e);
            }
        }
        
        // Return all errors encountered (empty if successful)
        errors
    }
    
    /// Set the maximum number of solutions
    pub fn set_max_solutions(&mut self, max_solutions: usize) {
        // Update both the engine's limit and the statistics
        self.max_solutions.set(max_solutions);
        self.stats.max_solutions = max_solutions;
    }
    
    /// Set the maximum stack depth
    pub fn set_max_stack_depth(&mut self, max_depth: usize) {
        // Update the statistics (used when creating contexts)
        self.stats.max_stack_depth = max_depth;
    }
    
    /// Reset statistics
    pub fn reset_stats(&mut self) {
        // Preserve configuration values
        let max_solutions = self.stats.max_solutions;
        let max_stack_depth = self.stats.max_stack_depth;
        
        // Create fresh statistics
        self.stats = EngineStats::new();
        
        // Restore configuration values
        self.stats.max_solutions = max_solutions;
        self.stats.max_stack_depth = max_stack_depth;
        
        // Recalculate clause count from current database
        self.stats.clause_count = self.clauses.len();
        
        // Recalculate predicate counts by scanning all clauses
        for clause in &self.clauses {
            if let Some((functor, arity)) = clause.head_functor_arity() {
                self.stats.add_predicate(functor, arity);
            }
        }
    }
}

impl Default for PrologEngine {
    fn default() -> Self {
        Self::new()
    }
}

// Link to the test module
#[cfg(test)]
#[path = "engine_tests.rs"]
mod tests;