#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "9. Operational Semantics", is-chapter: true)

In this and the next two chapters, we will see how to use Lean to specify the syntax and semantics of programming languages, to prove properties of the semantics, and to reason about concrete programs.

This chapter is heavily inspired by Chapter 7 of Concrete Semantics: With Isabelle\/HOL \[23\].

= 9.1 Formal Semantics <formal-semantics>

A formal semantics allows us to specify and reason about a programming language and about individual programs written in that language. It can form the basis of verified compilers, interpreters, verifiers, static analyzers, type checkers, and more. Without formal proofs, these tools are almost always incorrect.

Consider WebAssembly, a new assembly-like language for web browsers, designed as a portable target for compiling high-level languages such as C++ and Rust. A researcher, Conrad Watt \[27\], formalized its semantics and type system using the Isabelle\/HOL proof assistant. He found many issues (our italics):

We have produced a full Isabelle mechanisation of the core execution semantics and type system of the WebAssembly language. In addition, we have created a mechanised proof for the type soundness properties stated in the working group’s paper. In order to complete this proof, several deficiencies in the official WebAssembly specification, uncovered by our proof and modelling work, needed to be corrected by the specification authors. In some cases, these meant that the type system was originally unsound.

We have maintained a constructive dialogue with elements of the working group, mechanising and verifying new features as they are added to the specification. In particular, the mechanism by which a Web-Assembly implementation interfaces with its host environment was not formally specified in the working group’s original paper. Extending our mechanisation to model this feature revealed a deficiency in the WebAssembly specification that sabotaged the soundness of the type system.

Watt’s research is only one example among many. Proof assistants are widely used for programming language research. Every year, a substantial fraction of the papers presented at the Principles of Programming Languages (POPL) conference are formalized. This is possible because comparatively little machinery is needed to get started. The proofs tend to have lots of cases, which is a good match for computers. Moreover, proof assistants are extremely convenient to keep track of what needs to be changed as we extend a programming language with more features.

= 9.2 A Minimalistic Imperative Language <a-minimalistic-imperative-language>

We introduce WHILE1, a minimalistic imperative language with the following grammar:

```lisp
S ::= skip                 (no-op)
     | x := a               (assignment)
     | S; S                 (sequential composition)
      if b then S else S    (conditional statement)
      while b do S          (while loop)
```

where S stands for a statement (also called command or program), x for a program variable, a for an arithmetic expression, and b for a Boolean expression.

In our grammar, we deliberately leave the syntax of arithmetic and Boolean expressions unspecified. In Lean, we have the choice:

We can use a type such as AExp from Section 2.1 and similarly for Booleans.

We can simply decide that an arithmetic expression is a function from states to numbers (e.g., State → N) and a Boolean expression is a predicate over states (e.g., State → Bool or State → Prop). A State is a mapping from program variables to values. Thus, x + y + 1 would be represented by the function fun s : State → s "x" + s "y" + 1, and a ≠ b would be represented by the predicate fun s : State → s "a"≠ s "b".

These two options correspond to the difference between deep and shallow embeddings. A deep embedding of some syntax (expression, formula, program, etc.) consists of an abstract syntax tree specified in the proof assistant (e.g., AExp) with a semantics (e.g., eval). In contrast, a shallow embedding simply reuses the corresponding mechanisms from the logic (e.g., functions and predicates).

A deep embedding allows us to reason about a program’s syntax. A shallow embedding is more lightweight, because we can use it directly, without having to define a semantics. A shallow embedding is its own semantics.

In Chapter 7, we used a shallow embedding of effectful programs. Here, we will use a deep embedding of programs (which we find interesting and want to study closely) and a shallow embedding of arithmetic and Boolean expressions (which we find less interesting). Our Lean definition of programs follows:

```ocaml
inductive Stmt : Type where
  | skip      : Stmt
  | assign    : String → (State → N) → Stmt
  | seq       : Stmt → Stmt → Stmt
  | ifThenElse : (State → Prop) → Stmt → Stmt → Stmt
  | whileDo : (State → Prop) → Stmt → Stmt
```

1Fans of backronyms might enjoy this one: Weak Hypothetical Imperative Language Example.

The infix syntax S; T abbreviates Stmt.seq S T.

The correspondence between the inductive type’s constructors and the WHILE grammar rules should be clear. Variables are represented by strings. The type State is defined as String → N, a mapping from variable names to values. For simplicity, our program variables are all of type natural number, and all possible variable names exist in the state and are assigned a value.

The following small program illustrates the deeply embedded WHILE syntax (and its shallowly embedded aspects):

```ocaml
def sillyLoop : Stmt :=
  Stmt.whileDo (fun s → s "x" > s "y")
    (Stmt.skip;
     Stmt.assign "x" (fun s → s "x" - 1))
```

= 9.3 Big-Step Semantics <big-step-semantics>

An operational semantics corresponds to an idealized interpreter. There are two main variants: big-step semantics and small-step semantics. We will start by giving a big-step semantics to our WHILE language.

In a big-step operational semantics (also called natural semantics), judgments have the form (S, s) ⇒⇒■ t and the following intuitive interpretation:

Starting in a state s, executing S may terminate in the state t.

For deterministic languages such as WHILE, since programs always have a single outcome, “may terminate” means the same as “must terminate” or “terminates.”

In accordance with the definition of WHILE programs, a state s is a function of type String → N. An example judgment follows:


$ (x := x + y ; y := 0, [x |-> 3, y |-> 5]) ==> [x |-> 8, y |-> 0] $


We use the informal notation \[x → 3, y → 5\] to represent the function fun v if v = "x" then 3 else if $v = y$ then 5 else 0 and similarly for \[x → 8, y → 0\]. Intuitively, the judgment holds.

The traditional way to specify such a semantics is through a formal system of derivation rules, in the style of the typing rules presented in Sections 1.3 and 4.6. The derivation rules for big-step semantics judgments are given below. The rules can be seen as an idealized interpreter for WHILE programs.

$frac(o v e r b r a c e ( ( sans(s k i p) "," sans(s) ) ==> sans(s) ) ^ ( sans(S K I P) ) sans(A S S I G N), u n d e r b r a c e ( ( sans(s) : = sans(a) "," sans(s) ) ==> sans(s) [ sans(x) |-> sans(a) sans(s) ] ) _ ( ) sans(A S S I G N)) u n d e r b r a c e ( u n d e r b r a c e ( ( sans(s) , sans(s) ) ==> sans(t) ) _ ( ) quad ( sans(T) , sans(t) ) ==> sans(u) ) _ ( ) sans(S E Q) u n d e r b r a c e ( quad ( sans(s) , sans(s) ) ==> sans(t) ) _ ( ) u n d e r b r a c e ( quad ( sans(s) , sans(s) ) ==> sans(t) ) _ ( ) u n d e r b r a c e ( quad sans(I F - T R U E) quad sans(i f) sans(b s i s t r u e) ) _ ( )$

$( frac(( sans(( T )) "," sans(( s )) ) ==> sans(( t )), u n d e r b r a c e ( ( sans(( i f )) sans(( b )) sans(( t h e n )) sans(( S e l s e )) sans(( T )) "," sans(( s )) ) ==> sans(( t )) ) _ ( )) ) & ( ( ) sans(( I F - )) sans(( F A L S E )) quad sans(( i f )) dots )$

In the rules, a s denotes the value of arithmetic expression a in state s, and similarly for b s. Moreover, the syntax s\[x → n\] represents the state that is identical to s except that it maps the variable x to n. Formally:

$sans(s) [ sans(x) |-> sans(n) ] = ( sans(f u n) sans(v) |-> sans(i f) sans(v) = sans(x) sans(t h e n) sans(n) sans(e l s e) sans(s) sans(v) )$

This syntax is provided by LoVelib.

The most complicated rule is undoubtedly While-True. Intuitively, it can be understood as follows:

Assume condition b is true in state s. If (1) executing S in state s leads to state t and (2) executing while b do S from state t leads to state u, then executing while b do S in state s leads to state u.

Another way to think about While-True is in terms of loop unrolling. If the loop condition is true, while b do S is equivalent to the compound statement S; while b do S. The two premises of While-True correspond to the two premises of the instance of the Seq rule for S; while b do S.

As an exercise, let us derive the example judgment above. Let s := \[x → 3, $y |-> 5], upright(t):= [x |-> 8, y |-> 5]$ , and u : = \[x → 8, y → 0\]. Then we have

$frac(overline((x:x+y","s) ==> t), (x:x+y","s) ==> t) x r i g h t a r r o w (overline(A S S I G N)) overline((y:x+y","t) ==> u) overline(A S S I G N)$

The derivation rules can be read intuitively. Consider Seq:

If (1) executing S in state s leads to state t and (2) executing T in state t leads to state u, then executing the sequential composition S; T in state s leads to state u.

The conditions (1) and (2) correspond to the two premises of Seq.

In Lean, a big-step semantics judgment is represented by an inductive predicate whose introduction rules closely follow the derivation rules above:

```txt
inductive BigStep : Stmt × State → State → Prop where
  | skip (s) :
    BigStep (Stmt.skip, s) s
  | assign (x a s) :
    BigStep (Stmt.assign x a, s) (s[x → a s])
  | seq (S T s t u) (hS : BigStep (S, s) t)
      (hT : BigStep (T, t) u) :
    BigStep (S; T, s) u
```

= 9.4. Properties of the Big-Step Semantics <properties-of-the-big-step-semantics>

```ocaml
| if_true (B S T s t) (hcond : B s)
    (hbody : BigStep (S, s) t) :
  BigStep (Stmt.ifThenElse B S T, s) t
| if_false (B S T s t) (hcond : ¬ B s)
    (hbody : BigStep (T, s) t) :
  BigStep (Stmt.ifThenElse B S T, s) t
| while_true (B S s t u) (hcond : B s)
    (hbody : BigStep (S, s) t)
    (hrest : BigStep (Stmt.whileDo B S, t) u) :
  BigStep (Stmt.whileDo B S, s) u
| while_false (B S s) (hcond : ¬ B s) :
  BigStep (Stmt.whileDo B S, s) s
```

Using an inductive predicate as opposed to a recursive function allows us to cope with nontermination (a diverging while) and, for languages richer than WHILE, nondeterminism. It also arguably provides a nicer syntax, closer to the judgment rules that are traditionally used in the scientific literature. If we were instead to attempt a recursive definition such as

```scala
def eval : Stmt → State → State
  | Stmt.skip,            s => s
  | Stmt.assign x a,      s => s[x → a s]
  | Stmt.ifThenElse b S T, s =>
    if b s then eval S s else eval T s
  | S; T,                 s => eval T (eval S s)
  | Stmt.whileDo b S,     s =>
    if b s then eval (Stmt.whileDo b S) (eval S s) else s
```

we would face nontermination of the Stmt.whileDo case. Indeed, since the program Stmt.whileDo (fun \_ True) Stmt.skip loops forever, trying to evaluate it using eval would never return.

Equipped with a big-step semantics, we can reason about concrete programs such as the one defined in Section 9.2 and prove theorems such as the following:

```python
theorem sillyLoop_from_1_BigStep :
    (sillyLoop, (fun _ → 0)["x" → 1]) → (fun _ ↔ 0) :=
  by
    rw [sillyLoop]
    apply BigStep.while_true
    · simp
     apply BigStep.seq
      · apply BigStep.skip
      · apply BigStep.assign
     simp
      apply BigStep.while_false
      simp
```

= 9.4 Properties of the Big-Step Semantics <properties-of-the-big-step-semantics-1>

A big-step semantics allows us to reason about concrete programs, proving theorems relating final states with initial states. Perhaps as importantly, it allows us to prove properties of the programming language, such as determinism and nontermination.

We start with determinism. It may seem like a trivial property, but it is easy to mistype a rule and obtain nondeterminism. For example, in the rule for assignment, if we mistakenly write BigStep (Stmt.assign x a, s)(s\[y → a s\]) with y instead of x, we can suddenly use the rule to modify any variable y we please. In other words, an execution of the program could modify any variable at random. So let us verify that our WHILE language really is deterministic:

```txt
theorem BigStep_deterministic {Ss l r} (hl : Ss ⇒⇒■ l)
      (hr : Ss ⇒⇒■ r) :
    l = r
```

The Lean proof is in the demonstration file associated with this chapter. For technical reasons, the pair (S, s) is represented by a single variable Ss. We content ourselves with an informal proof sketch:

The proof is by rule induction over (S, s) ⇒⇒■ l.

Case Skip: To have (skip, s) ⇒⇒■ l, we need l = s. Similarly, by case analysis on (skip, s) ⇒⇒■ r, we obtain r = s. Hence, l = r.

Case Assign: Similar to Skip.

Case Seq: We have the hypotheses $( sans(S), sans(s) ) ==> sans(t), ( sans(T), sans(t) ) ==> sans(l), ( sans(S), sans(s) )$ ⇒⇒■ t’, and (T, t’) ⇒⇒■ r and the induction hypotheses ∀r, (S, s) ⇒⇒■ r → t = r and ∀r, (T, t) ⇒⇒■ r → l = r. From the first induction hypothesis together with (S, s) ⇒⇒■ t’, we derive t = t’. From the second induction hypothesis together with (T, t’) ⇒⇒■ r, we derive l = r.

Case If-True: Since b s is true, (if b then S else T, s) ⇒⇒■ r can only have been derived using If-True and thus (S, s) ⇒⇒■ r. The induction hypothesis is ∀r, (S, s) ⇒⇒■ r → l = r. We can apply (S, s) ⇒⇒■ r to it to obtain l = r.

Case If-False: Similar to If-True.

Case While-True: Similar to Seq.

Case While-False: Similar to Skip.

Given that the WHILE language is deterministic, for the big-step semantics, termination would amount to the following:

```txt
theorem BigStep_terminates {S s} :
    ∃t, (S, s) ⇒⇒■ t
```

This property means that for every statement S and state s, there exists a state t such that executing S starting in s may terminate in t. Because WHILE is deterministic, “may terminate” means the same as “must terminate.” However, the property does not hold.

When reasoning about an inductive predicate, it is often convenient to use inversion rules (Section 6.5). Accordingly, we prove the following rules:

```txt
@[simp] theorem BigStep_skip_Iff {s t} :
    (Stmt.skip, s) ⇒⇒■ t ↔ t = s
```

= 9.5. Small-Step Semantics <small-step-semantics>

```txt
@[simp] theorem BigStep_assign_Iff {x a s t} :
    (Stmt.assign x a, s) → t ↔ t = s[x → a s]
@[simp] theorem BigStep_seq_Iff {S T s u} :
    (S; T, s) ⇒⇒■ u ↔ (∃t, (S, s) ⇒⇒■ t ∧ (T, t) ⇒⇒■ u)

@[simp] theorem BigStep_if_Iff {B S T s t} :
    (Stmt.ifThenElse B S T, s) ⇒⇒■ t ↔
    (B s ∧ (S, s) ⇒⇒■ t) ∨ (¬ B s ∧ (T, s) ⇒⇒■ t)
theorem BigStep_while_Iff {B S s u} :
    (Stmt.whileDo B S, s) ⇒⇒■ u ↔
    (B s ∧ ∃t, (S, s) ⇒⇒■ t ∧ (Stmt.whileDo B S, t) ⇒⇒■ u)
    ∨ (¬ B s ∧ u = s)
@[simp] theorem BigStep_while_true_Iff {B S s u}
      (hcond : B s) :
    (Stmt.whileDo B S, s) ⇒⇒■ u ↔
    (∃t, (S, s) ⇒⇒■ t ∧ (Stmt.whileDo B S, t) ⇒⇒■ u)
@[simp] theorem BigStep_while_false_Iff {B S s t}
      (hcond : ¬ B s) :
    (Stmt.whileDo B S, s) ⇒⇒■ t ↔ t = s
```

We add the rules to the simp set, except for BigStep\_while\_Iff, which would make simp loop.

= 9.5 Small-Step Semantics <small-step-semantics-1>

A limitation of big-step semantics is that they do not let us reason about intermediate states. From a judgment (S, s) ⇒⇒■ t, all we see is the initial state s and the final state t. This is too coarse-grained to reason about multithreaded programs, where several processes can interact with each other’s intermediate states. Moreover, for nondeterministic languages, big-step semantics offer no general way to express termination: A judgment indicates a possibility (executing S in state s may result in state t), not a necessity.

Small-step operational semantics provide a finer view. The transition predicate ⇒ has type Stmt × State → Stmt × State → Prop. Intuitively, $( sans(S) , sans(s) ) => ( sans(T))$ t) means that executing one step of program S in state s leaves the program T to be executed, in state t. If there is nothing left to be executed, we put skip.

An execution is a finite or infinite chain $( sans(S _ ( 0 )) , sans(s _ ( 0 )) ) => ( sans(S _ ( 1 )) , sans(s _ ( 1 )) ) => dots.c sans(o f)$ “small” ⇒ steps. A pair (S, s) is called a configuration; it is final if no transition of the form (S, s) ⇒ (T, t) is possible, for any (T, t). A execution follows:

$& ( ) & ( ( sans(x) : = sans(x) + sans(y) ; sans(y) : = sans(o) , [ sans(x) |-> sans(3) , sans(y) |-> sans(5) ] ) ) \ & ( ) & ( => ( sans(s k i p) ; sans(y) : = sans(o) , [ sans(x) |-> sans(8) , sans(y) |-> sans(5) ] ) ) \ & ( ) & ( => ( sans(y) : = sans(o) , [ sans(x) |-> sans(8) , sans(y) |-> sans(5) ] ) ) \ & ( ) & ( => ( sans(s k i p) , [ sans(x) |-> sans(8) , sans(y) |-> sans(6) ] ) )$

If we take the analogy of a computer processor, the S component of a configuration (S, s) can be thought of as a program counter, which indicates which instructions should be executed next. The step-by-step execution of a program resembles running a program in a debugger with a breakpoint at each step. The valid small-step judgments are given by derivation rules:

```txt
                                              Assign
              (x := a,s) ⇒(skip, s[x →a s])
                    (S, s) ⇒ (S’, s’)
                                         Seq-Step
                 (S; T, s) ⇒ (S’; T, s’)
                                        Seq-Skip
                  (skip; T, s) ⇒ (T, s)
                                       If-True if b s is true
       (if b then S else T, s) ⇒ (S, s)
                                      If-False if b s is false
       (if b then S else T, s) ⇒ (T, s)
                                                            While
(while b do S, s) ⇒ (if b then (S; while b do S) else skip, s)
```

The rules are reminiscent of the tennis game transition system of Section 6.1.2. These, too, specified small steps: from 0–0 to 15–0, to 15–15, and so on.

Unlike in the big-step semantics, there is no rule for skip in the small-step semantics. This is because a configuration of the form (skip, s) is considered final; skip is understood as the statement whose execution is trivial. By inspection of the rules, we can convince ourselves that a configuration is final if and only if its first component is skip.

Two rules concern sequential composition S; T. The first rule is applicable if some progress can be made executing S. But if S is skip, no progress can be made and the second rule applies.

The rules for if check the condition b and, depending on its truth value, put the then or the else branch as the remaining computation to perform.

For the while loop, there is a single unconditional rule that expands one iteration of the loop, introducing an if statement. It is then the role of the If-True and If-False rules to process the if. In the If-True case, we eventually reach the while loop again. This can continue forever for infinite loops.

In Lean, the small-step semantics is specified as follows:

```txt
inductive SmallStep : Stmt × State → Stmt × State → Prop
   where
  | assign (x a s) :
    SmallStep (Stmt.assign x a, s) (Stmt.skip, s[x → a s])
    seq_step (S S’ T s s’) (hS : SmallStep (S, s) (S’, s’)) :
    SmallStep (S; T, s) (S’; T, s’)
    seq_skip (T s) :
    SmallStep (Stmt.skip; T, s) (T, s)
  | if_true (B S T s) (hcond : B s) :
    SmallStep (Stmt.ifThenElse B S T, s) (S, s)
  | if_false (B S T s) (hcond : ¬ B s) :
    SmallStep (Stmt.ifThenElse B S T, s) (T, s)
  | whileDo (B S s) :
```

```txt
SmallStep (Stmt.whileDo B S, s)
  (Stmt.ifThenElse B (S; Stmt.whileDo B S) Stmt.skip, s)
```

Based on a small-step semantics, we can define a big-step semantics as follows:


$ ( sans(s) , sans(s) ) ==> sans(t) quad sans(i f) quad sans(a n d) quad sans(o n l y) quad sans(i f) quad ( sans(s) , sans(s) ) => s t a r quad ( sans(s k i p) , sans(t) ) $


where p\* denotes the reflexive transitive closure (RTC) of a binary predicate p. Alternatively, if we have already defined a big-step semantics, we can prove the above equivalence theorem to validate our definitions.

The main disadvantage of the small-step semantics is that we now have two predicates, ⇒ and ⇒\*, and the derivation rules and proofs tend to be more complicated than with big steps. This is clearly visible in the following example, in which we need to apply the theorem

= $sans(R T C) , sans(h e a d) : sans(? R) sans(? a) sans(? b) -> sans(R T C) sans(? R) sans(? b) sans(? c) -> sans(R T C) sans(? R) sans(? a) sans(? c)$ <mathsf-r-t-c-mathsf-h-e-a-d-mathsf-r-mathsf-a-mathsf-b-to-mathsf-r-t-c-mathsf-r-mathsf-b-mathsf-c-to-mathsf-r-t-c-mathsf-r-mathsf-a-mathsf-c>

= once for each small step: <once-for-each-small-step>

```txt
theorem sillyLoop_from_1_SmallStep :
    (sillyLoop, (fun _ → 0)["x" → 1]) ⇒*
    (Stmt.skip, (fun _ → 0)) :=
  by
    rw [sillyLoop]
    apply RTC.head
     apply SmallStep.whileDo
     apply RTC.head
       apply SmallStep.if_true
        aesop
       apply RTC.head
         apply SmallStep.seq_step
          apply SmallStep.seq_skip
         apply RTC.head
           apply SmallStep.seq_step
            apply SmallStep.assign
           apply RTC.head
             apply SmallStep.seq_skip
             apply RTC.head
               apply SmallStep.whileDo
               apply RTC.head
                 apply SmallStep.if_false
                 simp
                 simp
                 apply RTC.refl
```

= 9.6 Properties of the Small-Step Semantics <properties-of-the-small-step-semantics>

We can prove that a configuration (S, s) is final if and only if S = skip. Doing so ensures that we have not forgotten a derivation rule and hence that the smallsteps semantics cannot get stuck. The theorem statement is as follows:

```txt
theorem SmallStep_final (S s) :
    (¬ ∃T t, (S, s) ⇒ (T, t)) ↔ S = Stmt.skip
```

The proof is by structural induction on S. Like the big-step semantics, the small-step semantics is deterministic:

```txt
theorem SmallStep_deterministic {Ss Ll Rr}
      (hl : Ss ⇒ Ll) (hr : Ss ⇒ Rr) :
    Ll = Rr
```

The proof is by rule induction on hl or hr.

For the small-step semantics, a configuration $( sans(S) _ ( circle.tiny ) , sans(s) _ ( circle.tiny ) )$ terminates if all executions starting in it are finite: $( sans(S _ ( 0 )) , sans(s _ ( 0 )) ) => ( sans(S _ ( 1 )) , sans(s _ ( 1 )) ) => dots.c => ( sans(S _ ( n )) , sans(s _ ( n )) )$ . It is non-terminating if there exists an infinite chain $( sans(S) _ ( circle.tiny ) , sans(s) _ ( circle.tiny ) ) => ( sans(S) _ ( mono(1) ) , sans(s) _ ( mono(1) ) ) => dots.c$ The programming language as a whole is terminating if and only if all its configurations terminate. It is easy to show that the WHILE language is nonterminating, by taking S₀:= Stmt.whileDo (fun \_→ True) Stmt.skip. For any $S _ ( Theta ) ,$ we then have

$( sans(S _ ( circle.tiny )) , sans(s _ ( circle.tiny )) ) => ( sans(S _ ( circle.tiny )) , sans(s _ ( circle.tiny )) ) => ( sans(S _ ( circle.tiny )) , sans(s _ ( circle.tiny )) ) => dots.c$

We can define inversion rules about the small-step semantics, such as these:

```txt
theorem SmallStep_skip {S s t} :
    ¬ ((Stmt.skip, s) ⇒ (S, t))
```

```txt
@[simp] theorem SmallStep_seq_Iff {S T s Ut} :
    (S; T, s) ⇒ Ut ↔
    (∃S’ t, (S, s) ⇒ (S’, t) ∧ Ut = (S’; T, t))
    ∨ (S = Stmt.skip ∧ Ut = (T, s))
```

```txt
@[simp] theorem SmallStep_if_Iff {B S T s Us} :
    (Stmt.ifThenElse B S T, s) ⇒ Us ↔
    (B s ∧ Us = (S, s)) ∨ (¬ B s ∧ Us = (T, s))
```

A more fundamental result is the equivalence between the big-step and the small-step semantics:

```txt
theorem BigStep_Iff_RTC_SmallStep {Ss t} :
    Ss ⇒⇒■ t ↔ Ss ⇒* (Stmt.skip, t)
```

Recall that ⇒\* denotes the reflexive transitive closure of the small-step predicate ⇒. The theorem’s proof is beyond the scope of this course. We refer to Chapter 7 of Concrete Semantics: With Isabelle\/HOL \[23\] or to the demonstration file for this chapter.
