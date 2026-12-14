#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "8. Metaprogramming", is-chapter: true)

Like most proof assistants, Lean can be extended with custom tactics and other functionality. Programming Lean itself, as opposed to merely using it, is called metaprogramming. Lean’s metaprogramming framework mostly uses the same notions and syntax as Lean’s input language, so that we do not need to learn a different language to program Lean. Monads are used to access Lean’s state.

Abstract syntax trees, presented as inductive types, reflect internal data structures. The proof assistant’s internals are exposed through Lean functions, which we can use to access the current goal, unify terms, query and modify the global context, and set attributes (e.g., \@\[simp\]).

Here are some example applications of metaprogramming:

goal transformations (e.g., applying safe introduction rules, putting the goal in negation normal form);

heuristic proof search (e.g., applying unsafe introduction rules with backtracking);

decision procedures (e.g., for linear arithmetic, propositional logic);

definition generators (e.g., Haskell-style deriving for inductive types);

advisor tools (e.g., theorem finders, counterexample generators);

exporters (e.g., documentation generators);

ad hoc proof automation (to avoid boilerplate or duplication).

As mathematician and Lean user Kevin Buzzard wrote:1

If you find yourself “grinding” (to use a computer game phrase), doing the same sort of stuff over and over again because you need to do it to make progress, then you can try to persuade a computer scientist to write a tactic to do it for you (or even write your own tactic if you’re brave enough to write meta Lean code).

= 8.1 Tactic Combinators <tactic-combinators>

First, some terminology: A tactic fails if applying it produces an error; otherwise, it succeeds. One way for a tactic to succeed is to fully prove the goal. Another is to produce new subgoals that replace the current goal. Some tactics succeed by doing nothing.

1#link("https://xenaproject.wordpress.com/2020/02/09/lean-is-better-for-proper-maths-than-all-the-other-theorem-provers/")[https:\/\/xenaproject.wordpress.com\/2020\/02\/09\/lean-is-better-for-proper-mathsthan-all-the-other-theorem-provers\/]

When programming our own tactics, we often need to repeat some actions on several goals, or to recover if a tactic fails. Tactic combinators help in such cases. One of the most useful tactic combinators is repeat’ tactic. It invokes tactic repeatedly on all goals, then on the emerging subgoals, then on the emerging subsubgoals, and so on until tactic fails on all the available goals. Here is an example of repeat’ involving the Even predicate presented in Chapter 6:

```ocaml
theorem repeat’_example :
    Even 4 ∧ Even 7 ∧ Even 3 ∧ Even 0 :=
  by
    repeat’ apply And.intro
    repeat’ apply Even.add_two
```

After the first repeat’ line, the proof state consists of four goals:

```txt
⊢ Even 4       ⊢ Even 7        ⊢ Even 3       ⊢ Even 0
```

Notice that all conjunctions are gone. The second repeat’, which applies the theorem Even.add\_two : ∀k, Even k → Even (k + 2) over and over, leaves us with these goals:

```txt
⊢ Even 0       ⊢ Even 1        ⊢ Even 1       ⊢ Even 0
```

The first and last goals are annoying because they correspond to the theorem Even.zero. We can prove them by trying to apply Even.zero whenever applying Even.add\_two fails. This is achieved as follows:

```txt
theorem repeat’_first_example :
    Even 4 ∧ Even 7 ∧ Even 3 ∧ Even 0 :=
  by
    repeat’ apply And.intro
    repeat’
      first
      | apply Even.add_two
      | apply Even.zero
```

The tactic combinator first | tactic1 | · · · | tacticn first tries to execute its first argument, tactic1. If this fails, tactic2 is tried, and so on. If all the specified tactics fail, the entire combinator fails. In the example above, we have two unprovable goals left:

```txt
⊢ Even 1                 ⊢ Even 1
```

The next combinator, all\_goals tactic, invokes a tactic exactly once on each goal. The combinator succeeds only if tactic succeeds on all goals. It fails in the example below, because Even.add\_two cannot be applied to the goal ⊢ Even 0:

```txt
theorem all_goals_example :
    Even 4 ∧ Even 7 ∧ Even 3 ∧ Even 0 :=
  by
    repeat’ apply And.intro
    all_goals apply Even.add_two -- fails
```

= 8.1. Tactic Combinators <tactic-combinators-1>

To ignore failures of tactic, we can wrap it in the try combinator:

```txt
theorem all_goals_try_example :
    Even 4 ∧ Even 7 ∧ Even 3 ∧ Even 0 :=
  by
    repeat’ apply And.intro
    all_goals try apply Even.add_two
```

The resulting state is

```txt
⊢ Even 2       ⊢ Even 5        ⊢ Even 1       ⊢ Even 0
```

The construct try tactic is equivalent to first | tactic | skip, where skip is a tactic that succeeds without doing anything. Hence try tactic always succeeds. A related tactic is done: It succeeds if there are no goals left and fails otherwise.

Another variant is the any\_goals tactic combinator. It tries to invoke tactic once on each goal, but unlike all\_goals, it succeeds if tactic succeeds on any goal. The example

```ocaml
theorem any_goals_example :
    Even 4 ∧ Even 7 ∧ Even 3 ∧ Even 0 :=
  by
    repeat’ apply And.intro
    any_goals apply Even.add_two
```

results in the state

```txt
⊢ Even 2       ⊢ Even 5        ⊢ Even 1       ⊢ Even 0
```

This is the same state as in the previous example. In general, the difference is that any\_goals tactic can fail whereas all\_goals try tactic always succeeds.

Sometimes we want to leave a goal alone unless we can fully prove it. The combinator solve | tactic1 | · · · | tacticn first tries to execute its first argument, tactic1. If this fails to prove the goal, tactic2 is tried, and so on. If all the specified tactics fail to prove the goal, the entire combinator fails. (Compare this behavior with that of first | tactic1 | · · · | tacticn, which only requires one of the specified tactics to succeed, not to prove the goal.) Consider this example:

```txt
theorem any_goals_solve_repeat_first_example :
    Even 4 ∧ Even 7 ∧ Even 3 ∧ Even 0 :=
  by
    repeat’ apply And.intro
    any_goals
      solve
      | repeat’
          first
          | apply Even.add_two
          | apply Even.zero
```

The first and fourth goals are proved, and we are left with the two unprovable goals exactly as they stand in the theorem statement:

```txt
⊢ Even 7                  ⊢ Even 3
```

Note that the repeat’ combinator can lead to infinite looping. Consider this example:

```txt
theorem repeat’_Not_example :
    ¬ Even 1 :=
  by repeat’ apply Not.intro
```

The Not.intro rule is (?a → False) → ¬ ?a, so it applies once to transform the goal into ⊢ Even 1 → False. Because ¬ ?a is defined as ?a → False, the rule applies again, yielding the same goal again. The tactic loops.

Finally, the “and then” operator \<;\> can be used to join two tactics. The lefthand side is executed on the first goal. The right-hand side is executed on every emerging subgoal (but not on the original second goal, third goal, etc.). Thus, we can write

```txt
by
  induction n <;>
    aesop
```

instead of the more verbose

```txt
by
  induction n with
  | zero       => aesop
  | succ n’ ih => aesop
```

= 8.2 Macros <macros>

Let us do some actual metaprogramming, by coding a custom tactic as a macro. The tactic embodies the behavior we hardcoded in the solve example above:

```txt
macro "intro_and_even" : tactic =>
   ’ (tactic|
      (repeat’ apply And.intro
       any_goals
         solve
         | repeat’
             first
             | apply Even.add_two
             | apply Even.zero))
```

The first line declares intro\_and\_even as a macro belonging to the tactic syntactic category. On the remaining lines, the ’ (tactic| tactic) construct embeds the specified tactic, tactic, in a macro. The tactic itself is specified using standard syntax.

Once we have defined a custom tactic, we can invoke it in a proof:

```txt
theorem intro_and_even_example :
    Even 4 ∧ Even 7 ∧ Even 3 ∧ Even 0 :=
  by
    intro_and_even
```

This yields the subgoals

```txt
⊢ Even 7                  ⊢ Even 3
```

= 8.3 The Metaprogramming Monads <the-metaprogramming-monads>

Macros are a mechanism that can be used to program simple proof automation. For most metaprogramming tasks, however, we need to use the metaprogramming monads, MetaM and TacticM.

MetaM combines the attributes of several kinds of monads:

It is a state monad providing access to the global context (including all definitions and inductive types), notations, and attributes (e.g., the list of \@\[simp\] theorems), among others.

It behaves like an option monad. The metaprogram failure signals that a tactic has failed.

It supports tracing, so we can use the program logInfo to display messages.

It supports imperative constructs such as for–in loops, continue statements, and return statements.

TacticM extends MetaM with goal management: It provides access to the list of goals. It also allows us to run Lean to fill in the implicit { } and type class \[ \] arguments in expressions, to expand macros, and more.

Inside Lean, each goal is represented as a metavariable ?m standing for a missing term (typically, a proof term). Each metavariable has a type (typically, a proposition) and a local context specifying the variables and hypotheses that can be used to prove the goal associated with the metavariable.

Let us put TacticM to some use by defining a tactic that uses TacticM’s tracing facilities to display the Lean version number, the list of goals, and the target of the first goal (which Lean calls the main goal):

```txt
def traceGoals : TacticM Unit :=
  do
    logInfo m!"Lean version {Lean.versionString}"
    logInfo "All goals:"
    let goals ← getUnsolvedGoals
    logInfo m!"{goals}"
    match goals with
    | []    => return

      logInfo "First goal’s target:"
      let target ← getMainTarget
      logInfo m!"{target}"

elab "trace_goals" : tactic =>
  traceGoals
```

The code has many interesting features:

The first line declares a function traceGoals of type TacticM Unit—the type of tactics that return Unit (a trivial type of cardinality one). Notice that a metaprogramming function is defined using the same syntax as any Lean function.

The second line enters the monad. The remaining lines are effectful operations that access Lean’s internals.

The m!". . ." syntax specifies a string in which every occurrence of {term}, where term is a Lean term, is evaluated and serialized into a string. For example, if Lean.versionString is “v4.24.0”, then m!"Lean version {Lean. versionString}" evaluates to the string “Lean version v4.24.0”.

The last two lines, with the elab command, tell Lean’s parser to recognize the string “trace\_goals” as a tactic. When Lean encounters this tactic, it runs the metaprogram in the body of the elab command—here, traceGoals. (When we used the higher-level macro command earlier, elab was invoked under the hood.)

Here is an example of how we can use the new tactic:

```txt
theorem Even_18_and_Even_20 (α : Type) (a : α) :
    Even 18 ∧ Even 20 :=
  by
    apply And.intro
    trace_goals
    intro_and_even
```

The output, which is made visible by hovering over trace\_goals, is as follows:

```txt
Lean version v4.24.0
All goals:
[case left
α : Type
a : α
⊢ Even 18

 case right
α : Type
a : α
⊢ Even 20]
First goal’s target:
Even 18
```

Although Lean displays goals using the familiar goal syntax C ⊢ P, they are actually metavariables.

The constants used in the above program have the following types:

```txt
         logInfo : MessageData → TacticM Unit
getUnsolvedGoals : TacticM (List MVarId)
   getMainTarget : TacticM Expr
```

where MessageData represents a message, MVarId represents a metavariable identifier, and Expr represents a term.

= 8.4 First Example: An Assumption Tactic <first-example-an-assumption-tactic>

Our first larger example implements a hypothesis tactic that, like the predefined assumption tactic, looks for a hypothesis of the right type (i.e., the right proposition) and applies it to prove the goal:

8.4. First Example: An Assumption Tactic

```ocaml
def hypothesis : TacticM Unit :=
  withMainContext
    (do
       let target ← getMainTarget
       let lctx ← getLCtx
       for ldecl in lctx do
         if ! LocalDecl.isImplementationDetail ldecl then
           let eq ← isDefEq (LocalDecl.type ldecl) target
           if eq then
             let goal ← getMainGoal
             MVarId.assign goal (LocalDecl.toExpr ldecl)
             return
       failure)

elab "hypothesis" : tactic =>
  hypothesis
```

In the hypothesis function, we start by extracting the first goal’s target and the local context. To make sure that getLCtx gives us the local context of the current first goal, we pass the entire do block to the withMainContext function. In general, any TacticM computation is performed within an ambient local context that gives meaning to the free variables occurring in expressions. The withMainContext function sets this local context to the local context of the current first goal.

Inside the do block, we iterate over all declarations in the local context, using the convenient monadic construct for–in. For each local variable or hypothesis h that is not a so-called implementation detail (i.e., a hypothesis inserted by Lean that is invisible to users), we check if its type (typically, its proposition) is equal to the target up to computation and instantiation of metavariables. If so, we get the metavariable associated with the first goal and assign h to it, thereby proving the goal. Finally, we return.

Since goals are represented by metavariables, assigning a term to a metavariable ?m is Lean’s low-level way of proving a goal. New metavariables occurring in that term correspond to new subgoals that must be proved.

A simple invocation of hypothesis follows:

```txt
theorem hypothesis_example {α : Type} {p : α → Prop} {a : α}
      (hpa : p a) :
    p a :=
  by hypothesis
```

If we add tracing, we can see that α, p, and a are tried in turn before the matching hypothesis hpa is found and successfully applied.

The example used the following new constants:

```txt
                          getLCtx : TacticM LocalContext
LocalDecl.isImplementationDetail : LocalDecl → Bool
                          isDefEq : Expr → Expr → TacticM Bool
                   LocalDecl.type : LocalDecl → Expr
                      getMainGoal : TacticM MVarId
                    MVarId.assign : MVarId → Expr → TacticM Unit
                LocalDecl.toExpr : LocalDecl → Expr
                failure {α : Type} : TacticM α
```

= 8.5 Expressions <expressions>

The metaprogramming framework revolves around the type Expr of expressions or terms. An important component of expressions are names, of type Name. We begin with them.

Names can be specified using a single backtick. For example, ’ x represents the name x, which can be given to a variable or constant. When referring to constants, we must specify the full name, including namespaces; thus, to refer to the Even predicate of Chapter 6, we must write ’ LoVe.Even and not ’ Even.

If we want to refer to an existing constant, Lean offers the double-backtick syntax, which looks up the name using Lean’s usual name elaboration rules and expands it to its full name. Thus, both ’ ’ Even and ’ ’ LoVe.Even refer to the name LoVe.Even, and if we write some name that is not declared, such as ’ ’ EvenIf, Lean gives an error.

The type Expr is defined as follows:

```txt
inductive Expr : Type where
 | const : Name → List Level → Expr
  | sort : Level → Expr
  | fvar   : FVarId → Expr
 | mvar    : MVarId → Expr
 | app     : Expr → Expr → Expr
 | lam     : Name → Expr → Expr → BinderInfo → Expr
  | bvar  : Nat → Expr
  | forallE : Name → Expr → Expr → BinderInfo → Expr
  | letE : Name → Expr → Expr → Expr → Bool → Expr
  | lit   : Literal → Expr
 | mdata : MData → Expr → Expr
 | proj   : Name → Nat → Expr → Expr
```

Let us review the main constructors:

Expr.const name levels represents a constant called name, such as Nat.add or N. The levels argument represents universe levels, a concept that will be explained in Chapter 12. For example, Expr.const ’ ’ Nat.add \[\] represents Nat.add and Expr.const ’ Nat \[\] ’ represents Nat (i.e., N).

Expr.sort level is used to represent the types of types. For example, Expr. sort Level.zero stands for Prop, and Expr.sort (Level.succ Level.zero) stands for Type.

Expr.fvar id represents a free variable in the local context (e.g., a, h). The id argument is a unique identifier for the variable.

Expr.mvar id represents a metavariable, i.e., a variable ?m with a question mark. The id argument is a unique identifier for the metavariable.

Expr.app t u represents the application of a function t to an argument u. For example, Expr.app (Expr.const ’ Nat.succ ’ \[\] (Expr.const ’ ’ Nat.zero \[\]) represents Nat.succ Nat.zero.

Expr.lam name σ t bi represents an anonymous function (or λ-expression). The name argument is the bound variable’s name, the σ argument is the bound variable’s type, the t argument is the function’s body, and the bi argument stores whether the variable is an explicit ( ), implicit { }, or type class \[ \] argument.

Expr.bvar i represents a bound variable, using a notation known as De Bruijn index. Expr.var 0 refers to the variable bound by the closest binder, Expr.var 1 refers to the variable bound by the second closest binder, and so on. Thus,

```htaccess
Expr.lam ’ x (Expr.const ’ ’ Nat []) (Expr.bvar 0)
  BinderInfo.default
```

represents fun x : N → x, and

```txt
Expr.lam ’ x (Expr.const ’ ’ Nat [])
  (Expr.lam ’ y (Expr.const ’ ’ Nat []) (Expr.bvar 1)
     BinderInfo.default)
  BinderInfo.default
```

represents fun x y : N → x.

Expr.forallE name σ τ bi represents a possibly dependent function type. The name argument is the name of the bound variable, the σ argument is the domain type, the τ argument is the result type, and bi is as for Expr.lam above. For example,

```txt
Expr.forallE ’ n (Expr.const ’ ’ Nat [])
  (Expr.app (Expr.const ’ ’ Even []) (Expr.bvar 0))
  BinderInfo.default
```

represents (n : N) → Even n (also written ∀n : N, Even n), and

Expr.forallE ’ dummy (Expr.const ’ Nat \[\]) (Expr.const ’ Bool \[\]) BinderInfo.default

represents N → Bool.

= 8.6 Second Example: A Conjunction-Destructing Tactic <second-example-a-conjunction-destructing-tactic>

In this and the next section, we define two further tactics that accomplish welldefined tasks. The first of these two tactics, called destruct\_and, automates the elimination of conjunctions in premises. Our aim is to automate proofs such as the following:

```verilog
theorem abc_a (a b c : Prop) (h : a ∧ b ∧ c) :
    a :=
  And.left h

theorem abc_b (a b c : Prop) (h : a ∧ b ∧ c) :
    b :=
  And.left (And.right h)

theorem abc_bc (a b c : Prop) (h : a ∧ b ∧ c) :
    b ∧ c :=
  And.right h

theorem abc_c (a b c : Prop) (h : a ∧ b ∧ c) :
    c :=
  And.right (And.right h)
```

In each case, we would like to simply write by destruct\_and h as the proof. Our tactic relies on a helper function, which takes as argument a proof term hP (initially the hypothesis h) from which we extract conjuncts:

```txt
partial def destructAndExpr (hP : Expr) : TacticM Bool :=
  withMainContext
    (do
       let target ← getMainTarget
       let P ← inferType hP
       let eq ← isDefEq P target
       if eq then
         let goal ← getMainGoal
         MVarId.assign goal hP
         return true
       else
         match Expr.and? P with
         | Option.none        => return false
         | Option.some (Q, R) =>
           let hQ ← mkAppM ’ ’ And.left #[hP]
           let success ← destructAndExpr hQ
           if success then
             return true
           else
             let hR ← mkAppM ’ ’ And.right #[hP]
             destructAndExpr hR)
```

As with hypothesis, we pass the entire do block to the withMainContext function. This ensures that inferType and isDefEq operate within the right local context. Inside the do block, we first extract the first goal’s target and hP’s type (typically, its proposition) P. If they are equal up to computation and instantiation of metavariables, we close the goal by assigning to its metavariable, as we did in the hypothesis example, and we return true to indicate success. Otherwise, we check whether hP’s proposition is of the form Q ∧ R. If so, we call the helper function recursively with the proof term hQ := And.left hP, which is a proof of Q. If this succeeds, we are done; otherwise, we try the proof term hR := And.right hP, which is a proof of R.

Note the presence of the keyword partial at the beginning of the function definition. It is needed here because Lean fails to prove that the function always terminates. Since the function will be used only as a metaprogram, and not inside a proposition, termination is optional, and we can disable the termination check by specifying partial.

Also noteworthy is the mkAppM function, which is used to construct a curried application of a constant to an array of arguments. Arrays are similar to lists but are written prefixed with the symbol \# (e.g., \#\[1, 2, 3\]). Using mkAppM is more convenient than applying the Expr.app constructor multiple times. Additionally, mkAppM allows us to omit implicit arguments such as the propositions Q and R, which we would otherwise have to provide as arguments to And.left and And.right.

The main function has very little left to do:

```txt
def destructAnd (name : Name) : TacticM Unit :=
  withMainContext
    (do
       let h ← getFVarFromUserName name
       let success ← destructAndExpr h
       if ! success then
         failure)

elab "destruct_and" h:ident : tactic =>
  destructAnd (getId h)
```

The function retrieves the hypothesis h using getFVarFromUserName and calls the helper function. If the helper returns false, the tactic fails.

We can now use our new gadget on the motivating examples:

```verilog
theorem abc_a_again (a b c : Prop) (h : a ∧ b ∧ c) :
    a :=
  by destruct_and h

theorem abc_b_again (a b c : Prop) (h : a ∧ b ∧ c) :
    b :=
  by destruct_and h

theorem abc_bc_again (a b c : Prop) (h : a ∧ b ∧ c) :
    b ∧ c :=
  by destruct_and h

theorem abc_c_again (a b c : Prop) (h : a ∧ b ∧ c) :
    c :=
  by destruct_and h
```

The following new constants were used in the above metaprogram:

```txt
           inferType : Expr → TacticM Expr
           Expr.and? : Expr → Option (Expr × Expr)
              mkAppM : Name → Array Expr → TacticM Expr
getFVarFromUserName : Name → TacticM Expr
```

= 8.7 Third Example: A Direct Proof Finder <third-example-a-direct-proof-finder>

Sometimes we state a theorem, prove it, and later realize that the theorem already existed. This can be prevented by using prove\_direct, a tactic that traverses all available theorems and checks whether one of them can prove the current goal. We will review its code in steps.

The first step is a function isTheorem that returns true if a declaration is an axiom or a theorem and false otherwise:

```txt
def isTheorem : ConstantInfo → Bool
  | ConstantInfo.axiomInfo _ => true
  | ConstantInfo.thmInfo _ => true
  | _                       => false
```

We will use this function to filter out the declarations that do not interest us. The next function applies the theorem called name to the current goal:

```txt
def applyConstant (name : Name) : TacticM Unit :=
  do
    let cst ← mkConstWithFreshMVarLevels name
    liftMetaTactic (fun goal → MVarId.apply goal cst)
```

Given a name, the mkConstWithFreshMVarLevels function creates an expression cst representing the constant. The allusion to “fresh metavariable levels” in the function’s name will become clearer in Chapter 12. MVarId.apply (not to be confused with MVarId.assign) then applies the constant to the current goal, setting?m := cst ?m1 . . . ?mn and returning the fresh metavariables ?mj, which represent the premises of cst.

The liftMetaTactic function retrieves the identifier of the first goal, runs the given function on the goal within the lower-level MetaM monad, and replaces the goal with the subgoals returned by the function.

The next function implements a combinator that behaves like \<;\> but that can be used from a metaprogram:

```ocaml
def andThenOnSubgoals (tac1 tac2 : TacticM Unit) :
    TacticM Unit :=
  do
    let origGoals ← getGoals
    let mainGoal ← getMainGoal
    setGoals [mainGoal]
    tac1
    let subgoals1 ← getUnsolvedGoals
    let mut newGoals := []
    for subgoal in subgoals1 do
      let assigned ← MVarId.isAssigned subgoal
      if ! assigned then
        setGoals [subgoal]
        tac2
        let subgoals2 ← getUnsolvedGoals
        newGoals := newGoals ++ subgoals2
    setGoals (newGoals ++ List.tail origGoals)
```

The TacticM monad keeps track of the current goals to prove. We can retrieve the list using getGoals and set it using setGoals. Setting the list of subgoals is useful if we want the tactic to temporarily focus on specific subgoals.

Here, we first focus on the first goal (setGoals \[mainGoal\]) and invoke the first tactic. For each subgoal that emerges, we focus on it (setGoals \[subgoal\]) and invoke the second tactic. All the unsolved subsubgoals emerging from the second tactic are collected in the mutable variable newGoals. Since proving a goal can sometimes instantiate another metavariable, we check at each iteration whether the current subgoal metavariable is assigned and skip the subgoal if it is. At the end, we update the goals to include all the pending goals: those in newGoals and all but the first goal of origGoals, which we have not considered.

In general, at the end of a tactic, we should make sure that the list of goals consists of all goals that remain to be proved. Otherwise, we may get cryptic errors such as

= declaration has metavariables <declaration-has-metavariables>

We also need a tactic that attempts to prove the goal using a theorem specified by its name and that invokes hypothesis to prove any emerging subgoals:

```txt
def proveUsingTheorem (name : Name) : TacticM Unit :=
  andThenOnSubgoals (applyConstant name) hypothesis
```

This is the programmatic equivalent of the proof apply name \<;\> hypothesis. Finally, we are ready to review the main function:

```txt
def proveDirect : TacticM Unit :=
  do
    let origGoals ← getUnsolvedGoals
    let goal ← getMainGoal
    setGoals [goal]
    let env ← getEnv
    for (name, info)
        in SMap.toList (Environment.constants env) do
      if isTheorem info && ! ConstantInfo.isUnsafe info then
        try
          proveUsingTheorem name
          logInfo m!"Proved directly by {name}"
          setGoals (List.tail origGoals)
          return
        catch _ =>
          continue
    failure

elab "prove_direct" : tactic =>
  proveDirect
```

We focus on the first goal, then iterate over all constants declared in the environment. If the constant is a theorem and is not “unsafe” (a Lean concept unrelated to our notion of unsafe rules and tactics), we try to apply it using our helper proveUsingTheorem. If this succeeds, we print “Proved directly by name,” where name is the name of the theorem, and return. On failure, we keep iterating. If the entire iteration is exhausted, we report a failure.

Here is the tactic in action:

```txt
theorem Nat.symm (x y : N) (h : x = y) :
    y = x :=
  by prove_direct
```

This prints “Proved directly by symm.” The message is helpful because we can apply the specified theorem directly instead of relying on the relatively slow prove\_ direct tactic. Specifically, we can apply the theorem symm in conjunction with hypothesis as follows:

```python
theorem Nat.symm_manual (x y : N) (h : x = y) :
    y = x :=
  by
    apply symm
    hypothesis
```

Here is a list of new constants featured in this example:

```txt
mkConstWithFreshMVarLevels : Name → TacticM Expr
            liftMetaTactic : (MVarId → MetaM (List MVarId)) →
                             TacticM Unit
              MVarId.apply : MVarId → Expr → MetaM (List MVarId)
                  getGoals : TacticM (List MVarId)
                   setGoals : List MVarId → TacticM Unit
         MVarId.isAssigned : MVarId → TacticM Bool
                     getEnv : TacticM Environment
               SMap.toList : ConstMap → List (Name × ConstantInfo)
     Environment.constants : Environment → ConstMap
     ConstantInfo.isUnsafe : ConstantInfo → Bool
```

This concludes our review of prove\_direct. A similar tactic is available as apply? in mathlib.

= 8.8 Miscellaneous Tactics <miscellaneous-tactics>

Although the focus of this chapter was on developing new tactics, we encountered three predefined tactics.

= skip <skip>

The skip tactic succeeds without doing anything. It is sometimes useful as a building block when we develop custom tactics.

= done <done>

The done tactic raises a failure if there are some goals left; otherwise, it succeeds without doing anything. Like skip, it can be useful as a building block.

= apply? <apply>

The apply? tactic searches the loaded libraries for a theorem that exactly proves the goal. On success, it suggests a tactic invocation of the form exact . . . , which can be inserted in the formalization.

= 8.9 Summary of Newly Introduced Lean Constructs <summary-of-newly-introduced-lean-constructs>

= Declaration <declaration>

partial prefixes declarations of possibly nonterminating metaprograms

= Quotations <quotations>

#table(
  columns: 2,
  ['n], [quotes a literal name], [''n], [quotes a literal name with elaboration and checking]
)

= Tactics <tactics>

apply? searches for a theorem that proves the current goal done fails if there are some goals left skip does nothing

= Tactic Combinators <tactic-combinators-2>

\<;\> invokes the second tactic on all subgoals from the first tactic all\_goals invokes a tactic once on each goal, expecting only successes any\_goals invokes a tactic once on each goal, expecting at least one success first | · · · | tries the tactics in turn until one succeeds repeat’ repeatedly invokes a tactic on all goals and subgoals until failure solve | · · · | tries to fully prove the current goal using the tactics in turn try tries to invoke a tactic; does nothing on failure

*Part III*

*Program Semantics*
