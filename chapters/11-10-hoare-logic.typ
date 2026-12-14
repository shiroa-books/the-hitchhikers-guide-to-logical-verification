#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "10. Hoare Logic", is-chapter: true)

If operational semantics corresponds to an idealized interpreter, Hoare logic corresponds to an idealized verifier. Hoare logic can be used to specify the semantics of a programming language, but it is particularly convenient to reason about concrete programs and prove them correct. It is named after its inventor, Charles Antony Richard (Tony) Hoare. Hoare logic is also called axiomatic semantics.

This chapter is heavily inspired by Chapter 12 of Concrete Semantics: With Isabelle\/HOL \[23\].

= 10.1 Hoare Triples <hoare-triples>

Hoare logic is a framework for deducing valid correctness formulas in a mechanical way, using a set of derivation rules. It allows us to reason directly about a program’s syntax, without concerning ourselves with its operational semantics. The approach is mechanical in the sense that the applicability of a derivation rule can easily be checked.

We start by introducing Hoare logic abstractly, without any connection to Lean. In a second step, we will see how we can embed Hoare logic judgments in Lean. The basic judgments of Hoare logic are called Hoare triples. They have the form $\{ sans(P) \} subset.eq \{ sans(Q) \}$ , where S is a WHILE statement, and P and Q are logical formulas over the program variables. For the moment, we imagine the formulas as syntactic objects built using the familiar connectives and quantifiers. The intended meaning of a Hoare triple is as follows:

If the precondition P is true before S is executed and the execution terminates normally, the postcondition Q is true at termination.

This is a partial correctness statement: The program is correct if it terminates normally; otherwise, the program might behave arbitrarily. For WHILE programs, the only way not to terminate normally is to enter an infinite loop. For other programming languages, infinite recursion and run-time errors such as division by zero may also result in divergence or abnormal termination.

Intuitively, all of the Hoare triples below should be valid:


$ \{ bold(1) bold(1) bold(2) bold(3) bold(b) := bold(4) bold(1) bold(b) = bold(4) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) bold(1) m a t h b f dots $



$ ( \{ mono(F a l s e) \} mono(s k i p) \{ mono(b) = mono(1 o) \} ) \ ( \{ mono(T r u e) \} mono(w h i l e) mono(i) != mono(1 o) mono(d o) mono(i) : = mono(i) + mono(1) \{ mono(i) = mono(1 o) \} ) $


The first three Hoare triples should be fairly natural. The fourth triple is vacuously true, since the precondition False can never be met. The part “If the precondition P is true” of the definition of Hoare triple is always false; hence the triple is true. The triple is equivalent to the proposition False → b = 10, which holds for any value of b. As for the fifth triple, there are no guarantees that control will escape the loop, but if it does escape, then the loop’s condition must be false on exit and hence we have the postcondition i = 10.

The following triples are bizarre but interesting:


$ ( ) & ( ( ) \{ sans(F a l s e) \} sans(S) \{ sans(T r u e) \} ) \ ( ) & ( ( ) \{ sans(F a l s e) \} sans(S) \{ sans(F a l s e) \} ) \ ( ) & ( ( ) \{ sans(T r u e) \} sans(S) \{ sans(T r u e) \} ) \ ( ) & ( ( ) \{ sans(T r u e) \} sans(S) \{ sans(F a l s e) \} ) $


The first two triples are true of any statement S (and therefore pointless): The precondition is never satisfied, so any postcondition holds vacuously. The third triple is always true as well, regardless of S. The fourth triple is true if S never terminates (e.g., S := while True do skip); otherwise, it is false.

= 10.2 Hoare Rules <hoare-rules>

Below we give a complete set of derivation rules for reasoning about WHILE programs:


$ ( ) & ( ( ) quad frac(overline(( ( sans(P ) sans(s k i p) ( sans(P )) )) sans(S K I P)), overline(( ( sans(Q ( a / x ) ) sans(x) : = sans(a) ( sans(Q )) )) sans(A S S I G N))) ) \ ( ) & ( ( ) quad frac(overline(( ( sans(P ) sans(s) ( sans(R )) ) overline(( ( m a t h s f d o ))))), ?)) $


In the Assign rule, the expression Q\[a\/x\] denotes the condition Q in which all occurrences of x are replaced by a. The rule is sometimes presented as


$ overline( ( QQ[a] ) times := a ( QQ[x] ) ) upright(A S S 1 G N) $


where \[x\] factors out the occurrences of $sans(X)$ in $sans(Q) .$

The Assign rule may seem counterintuitive because it works backwards: From the postcondition, it computes a precondition. Nevertheless, it correctly captures the semantics of the assignment statement, as illustrated below:


$ \{ \{ bold(o) = bold(o) \} times : = bold(o) \{ x = bold(o) \} \ \{ bold(o) = bold(o) and y = bold(5) \} times : = bold(o) \{ x = bold(o) and y = bold(5) \} \ \{ x + 1 >= bold(5) \} times : = x + 1 \{ x >= bold(5) \} $


Using elementary arithmetic, we can simplify the computed preconditions; for example, $Theta = Theta$ is equivalent to True, and $x + 1 >= 5$ is equivalent to $sans(x) >= 4 .$

The Seq rule requires us to come up with an intermediate condition R that holds after executing S and before executing T. Here is an example of Seq in action:


$ frac(overline( ( a = 2 ) b := a ( b = 2 ) ) overline( ( b = 2 ) ) overline( ( b = 2 ) ) overline( ( c := b ( c = 2 ) )), ?)overline( ( b = 2 ) ) overline( ( b = 2 ) ) overline( ( c := b ( c = 2 ) ) ) ( \{ a = 2 \} " " overline(b := a ) overline(c := b ( c = 2 ) ) overline( ( c := 2 ) ) overline( ( c = 2 ) )) $


The While rule is the most intricate. The condition P is called an invariant. It is the pre- and the postcondition of the loop itself but also of its body. The body’s precondition is strengthened with the knowledge that B must be true before executing the body. Similarly, the loop’s postcondition is strengthened with the knowledge that B must be false when the loop exits.

Consider an execution of a loop with n iterations. Suppose that the initial state is $bb( S ) _ ( c i r c l e d a s t )$ and that the state after the ith iteration of the loop is $s _ ( i ) .$ Then the following conditions will hold:


$ ( ( sans(P s) ) _ ( mono(o) ) ) & ( ( ) ) & ( ( sans(P s) ) _ ( mono(1) ) and ( sans(B s) ) _ ( mono(1) ) ) & ( ( ) ) & ( dots.c ) & ( ( ) ) & ( ( sans(P s) ) _ ( mono(n - 1) ) and ( sans(B s) ) _ ( mono(n - 1) ) ) & ( ( ) ) & ( ( sans(P s) ) _ ( mono(n) ) and ( not )( sans(B s) ) _ ( mono(n) ) ) $


If $n = 0 ,$ we immediately have that $sans(P s) _ ( mono(0) ) and not sans(B s) _ ( mono(0) )$ and never enter the loop.

Conseq is the only rule that has logical formulas among its premises, as opposed to Hoare triples. These conditions must be discharged, whether using pen and paper or a proof assistant. Conseq can be used to strengthen a precondition $( i . e . ,)$ make it more restrictive), weaken a postcondition (i.e., make it less restrictive), or both. An example derivation follows:


$ frac(x>8 -> x>4, ( x>4 ) y:=x ( y>4 ) ) x r i g h t a r r o w (A S I S I G N)y>4 -> y>6\ C O N S E Q $


Reading the tree from top to bottom, we have strengthened the triple’s precondition from $x > 4 upright(t o) x > 8$ and weakened the postcondition from $y > 4 upright(t o) y > 0.$ We can also read the tree from the bottom up: To prove the triple $\{ x > 8 \} y := x$ $\{ y > 0 \}$ , it suffices to prove $\{ x > 4 \} y := x \{ y > 4 \}$ , where the precondition is weakened and the postcondition is strengthened.

Except for Conseq, the rules are syntax-driven: We know which rule to apply in each case, simply by inspecting the statement at hand. For an assignment, we apply Assign; for a while loop, we apply While; and so on.

The rules Seq, If, and Conseq are bidirectional: Their conclusions are of the form $\{ P \} dots.h \{ Q \}$ for distinct mathematical variables P, Q. This can make them convenient to apply. By combining the other rules with Conseq, we can derive bidirectional variants:

$( ) & ( ( ) quad frac(sans(P) -> sans(Q), ( sans(P) ) sans(s k i p) ( sans(Q) ) ) sans(S K I P) ^ ( ' ) ) \ ( ) & ( ( ) quad frac(sans(P) -> sans(Q) [ sans(a) / sans(x) ], ( sans(P) ) sans(x) : = sans(a) ( sans(Q) ) ) sans(A S S I G N) ^ ( ' ) ) \ ( ) & ( ( ) quad frac( ( sans(P) and sans(B) ) sans(S) ( sans(P) ) wide sans(P) and not sans(B) -> sans(Q), ( sans(P) ) sans(w h i l e) sans(B) sans(d o) sans(S) ( sans(Q) ) ) sans(W H I L P) ^ ( ' ) )$

As an exercise, you could try to derive each of these rules from Skip, Assign, or While in tandem with Conseq.

= 10.3 A Semantic Approach to Hoare Logic <a-semantic-approach-to-hoare-logic>

A natural way to encode Hoare logic in Lean would be to proceed as we have done for the big- and small-step semantics: Define a syntactic notion of Hoare triple and an inductive predicate, with one introduction rule for each core Hoare rule; to represent pre- and postconditions, use predicates on states (State → Prop). Then we could prove soundness with respect to the big-step semantics, meaning the following: Whenever {P} S {Q} is derivable, if P s and (S, s) ⇒⇒■ t, then Q t. This is merely a logical rendition of the intuitive meaning of a Hoare triple:

If the precondition P is true before S is executed (i.e., P s) and the execution terminates normally (i.e., (S, s) ⇒⇒■ t), the postcondition Q is true at termination (i.e., Q t).

Instead of pursuing this approach, we propose to define Hoare triples semantically in Lean, in terms of the big-step semantics, so that they are correct by definition. Then we will derive the Hoare rules as theorems, instead of stating them as introduction rules. In conjunction with the use of predicates to represent formulas, this approach is resolutely semantic.

Hoare triples (for partial correctness) are defined as follows:

```txt
def PartialHoare (P : State → Prop) (S : Stmt)
    (Q : State → Prop) : Prop :=
  ∀s t, P s → (S, s) ⇒⇒■ t → Q t
```

Instead of writing PartialHoare P S Q, we introduce some syntactic sugar to allow {\* P \*} (S) {\* Q \*}, which is closer to the informal syntax {P} S {Q}.

The core Hoare rules are stated as follows:

```txt
theorem skip_intro {P} :
    {* P *} (Stmt.skip) {* P *}

theorem assign_intro (P) {x a} :
    {* fun s → P (s[x → a s]) *} (Stmt.assign x a) {* P *}

theorem seq_intro {P Q R S T} (hS : {* P *} (S) {* Q *})
      (hT : {* Q *} (T) {* R *}) :
    {* P *} (S; T) {* R *}
```

```txt
theorem if_intro {B P Q S T}
      (hS : {* fun s → P s ∧ B s *} (S) {* Q *})
      (hT : {* fun s → P s ∧ ¬ B s *} (T) {* Q *}) :
    {* P *} (Stmt.ifThenElse B S T) {* Q *}

theorem while_intro (P) {B S}
      (h : {* fun s → P s ∧ B s *} (S) {* P *}) :
    {* P *} (Stmt.whileDo B S) {* fun s → P s ∧ ¬ B s *}

theorem consequence {P P’ Q Q’ S}
      (h : {* P *} (S) {* Q *}) (hp : ∀s, P’ s → P s)
      (hq : ∀s, Q s → Q’ s) :
    {* P’ *} (S) {* Q’ *}
```

All of the above theorems have proofs based on the big-step semantics. Some of the triples—for example, the precondition in assign\_intro—need to refer to the state. We then use an anonymous function to access it. Recall that P and fun s P s are equal (by η-conversion). Moreover, for a premise written informally as P → Q, in Lean we must write ∀s, P s → Q s. As in Chapter 9, the syntax s\[x → n \] in the assignment rule denotes the state that is identical to s except that it maps x to n.

The following convenience rules can be derived from the core rules:

```verilog
theorem consequence_left (P’) {P Q S}
      (h : {* P *} (S) {* Q *}) (hp : ∀s, P’ s → P s) :
    {* P’ *} (S) {* Q *}

theorem consequence_right (Q) {Q’ P S}
      (h : {* P *} (S) {* Q *}) (hq : ∀s, Q s → Q’ s) :
    {* P *} (S) {* Q’ *}

theorem skip_intro’ {P Q} (h : ∀s, P s → Q s) :
    {* P *} (Stmt.skip) {* Q *}

theorem assign_intro’ {P Q x a}
      (h : ∀s, P s → Q (s[x → a s])):
    {* P *} (Stmt.assign x a) {* Q *}

theorem seq_intro’ {P Q R S T} (hT : {* Q *} (T) {* R *})
      (hS : {* P *} (S) {* Q *}) :
    {* P *} (S; T) {* R *}

theorem while_intro’ {B P Q S} (I)
      (hS : {* fun s → I s ∧ B s *} (S) {* I *})
      (hP : ∀s, P s → I s)
      (hQ : ∀s, ¬ B s → I s → Q s) :
    {* P *} (Stmt.whileDo B S) {* Q *}
```

Using the bidirectional assign\_intro’, we can derive a forward version of the assignment rule:

```txt
theorem assign_intro_forward (P) {x a} :
    {* P *}
    (Stmt.assign x a)
    {* fun s → ∃n₀, P (s[x → n₀]) ∧ s x = a (s[x → n₀]) *} :=
  by
    apply assign_intro’
    intro s hP
    apply Exists.intro (s x)
    simp [*]
```

The variable $sans(n) _ ( circle.tiny )$ stands for the value of x before the assignment. Hence, in the postcondition, $sans(s) [ sans(x) |-> sans(n) _ ( circle.tiny ) ]$ denotes the state before the assignment. Since P is a precondition, we have $sans(P) ( sans(s) [ sans(x) |-> sans(n) _ ( sans(0) ) ] )$ . In addition, the new value of x, given by s x, must be equal to the value of the expression a evaluated in the old state $sans(s) [ sans(x) |-> sans(n) _ ( sans(0) ) ]$

The forward rule is less convenient than the backward rule, because the post-condition contains an existential quantifier. It is possible to state a backward rule in a similar style, revealing a hidden symmetry:

```txt
theorem assign_intro_backward (Q) {x a} :
    {* fun s → ∃n′, Q (s[x → n′]) ∧ n′ = a s *}
    (Stmt.assign x a)
    {* Q *}
```

Notice that this existential quantifier can be eliminated using a one-point rule (Section 4.3). We then get the familiar backward rule assign\_intro, with fun s → P(s\[x → a s\]) as the precondition.

= 10.4 First Program: Exchanging Two Variables <first-program-exchanging-two-variables>

Let us employ Hoare logic to verify our first program: a three-line program that exchanges the values of its variables a and b, using t for temporary storage. The program is defined as follows:

```txt
def SWAP : Stmt :=
  Stmt.assign "t" (fun s → s "a");
  Stmt.assign "a" (fun s → s "b");
  Stmt.assign "b" (fun s → s "t")
```

The correctness statement is as follows:

```txt
theorem SWAP_correct (a0 b0 : N) :
    {* fun s → s "a" = a₀ ∧ s "b" = b₀ *}
    (SWAP)
    {* fun s → s "a" = b₀ ∧ s "b" = a₀ *}
```

The logical variables $( sans(a) ) _ ( Theta )$ and $sans(b) _ ( o d o t )$ “freeze” the initial value of the program variables a and b so that we can refer to them in the postcondition. After all, it would make no sense to use fun $s |-> s^(n)a^(n) = s^(n)b^(n) and s^(n)b^(n) = s^(n)a^(n)$ as the postcondition.

The correctness proof follows:

```txt
by
  apply PartialHoare.seq_intro’
```

```txt
apply PartialHoare.seq_intro’
apply PartialHoare.assign_intro
apply PartialHoare.assign_intro
apply PartialHoare.assign_intro
aesop
```

The applications of the sequential composition and assignment rules are guided by the program’s syntax. There are two sequential compositions and three assignments in the program and therefore as many invocations of the corresponding rules. We end up with a very aesthetically challenged subgoal:

```txt
⊢ ∀s : State,
   s "a" = a0 ∧ s "b" = b0 →
   s["t"→s "a"]["a"→s["t"→s "a"] "b"]
     ["b"→s["t"→s "a"]["a"→ s["t"→s "a"] "b"] "t"] "a" = b₀∧
    s["t"→s "a"]["a"→s["t"→s "a"] "b"]
     ["b"→s["t"→s "a"]["a"→ s["t"→s "a"] "b"] "t"] "b" = a。
```

Fortunately, simp \[\*\] at \* can reduce the subgoal dramatically, and aesop can even prove it fully automatically.

= 10.5 Second Program: Adding Two Numbers <second-program-adding-two-numbers>

Our second example computes m + n, leaving the result in m, using only these primitive operations: k + 1, k - 1, and k $!= circle.tiny$ (for arbitrary k):

```ocaml
def ADD : Stmt :=
  Stmt.whileDo (fun s → s "n" ≠ 0)
    (Stmt.assign "n" (fun s → s "n" - 1);
     Stmt.assign "m" (fun s → s "m" + 1))
```

Because of the presence of a while loop, the proof is more involved:

```ocaml
theorem ADD_correct (n0 m0 : N) :
    {* fun s → s "n" = n₀ ∧ s "m" = mo *}
    (ADD)
    {* fun s → s "n" = 0 ∧ s "m" = no + mo *} :=
  PartialHoare.while_intro'(fun s  s "n" + s "m" = n₀ + m₀)
    (by
       apply PartialHoare.seq_intro’
        apply PartialHoare.assign_intro
       apply PartialHoare.assign_intro
        aesop)
    (by aesop)
    (by aesop)
```

The first step is to apply the derived while rule with a loop invariant. Our invariant is that the sum of the program variables n and m must be equal to the desired mathematical result $n _ ( 0 ) + m _ ( 0 )$ where $sans(n) _ ( circle.tiny )$ and $sans(m) _ ( o d o t )$ correspond to the initial values of n and $sans(m) _ ( r )$ as required by the precondition.

How did we come up with this invariant? Even for a simple loop, finding a suitable invariant can be challenging. The difficulty is that the invariant must

+ be true when we enter the loop;
+ remain true after each iteration of the loop if it was true before the iteration;
+ be strong enough to imply the desired loop postcondition.

An invariant such as True meets requirements 1 and 2 but usually not 3. Similarly, False meets requirements 2 and 3 but not 1. In practice, invariants tend to be of the form


$ w o r k d o n e + w o r k r e m a i n i n g - d e s i r e d r e s u l t $


where + stands for some appropriate operator (not necessarily addition). When we enter the loop, work done will often be 0 (or some other appropriate “zero” value), and the invariant becomes


$ w o r k r e m a i n i n g = d e s i r e d r e s u l t $


This equation would have to be provable at the beginning of the loop—either from the postcondition of the previous statement or from the desired precondition of the entire program if there is no previous statement. When we exit the loop, work remaining should be 0 (or some variant thereof), and the invariant becomes


$ w o r k d o n e = d e s i r e d r e s u l t $


Often, work done takes the form of a variable in which we accumulate the result, whereas work remaining is similar to desired result but depends on program variables whose values change inside the loop and accounts for work done.

For the ADD program’s loop, the work done is m, the work remaining is n, and the desired result is $n _ ( 0 ) + m _ ( 0 )$ . When entering the loop, the invariant $m + n = n_(0) + m_(0)$ holds because then $sans(m) = sans(m) _ ( 0 )$ and $n = n _ ( 0 )$ . (Unusually, the work done is not 0 for this example, because we reuse the input m as our accumulator, as an optimization.) When exiting the loop, we have $n = 0 ,$ so the invariant becomes m $1 = n _ ( 0 ) + m _ ( 0 )$ . We can retrieve the result from m.

The while\_intro’ theorem is used directly as a proof term. It gives rise to three subgoals. The proofs that the invariant is implied by the desired precondition and that it implies the desired postcondition are trivial: They consist of a call to aesop. The only nontrivial subgoal is the condition that executing the body maintains the invariant.

For this example, Hoare logic really helps. Reasoning directly about the operational semantics would be inconvenient, because we would need induction to reason about the while loop. With Hoare logic, this induction is performed once and for all in the proof of the while\_intro rule.

= 10.6 A Verification Condition Generator <a-verification-condition-generator>

Verification condition generators (VCGs) are programs that apply Hoare logic rules, producing verification conditions that must be proved manually. We can think of them as mechanical civil servants that take care of the Hoare logic bureaucracy. As users, we must provide strong enough loop invariants as annotations in our programs. Hundreds of program verification tools are based on these principles.

VCGs typically work backwards from the postcondition, using backward rules— rules stated to have an arbitrary Q as their postcondition. This works well because the central rule of Hoare logic—the assignment rule—is backward.

```txt
theorem invWhile_intro {B I Q S}
      (hS : {* fun s → I s ∧ B s *} (S) {* I *})
      (hQ : ∀s, ¬ B s → I s → Q s) :
    {* I *} (Stmt.invWhileDo I B S) {* Q *} :=
  while_intro’ I hS (by aesop) hQ

theorem invWhile_intro’ {B I P Q S}
      (hS : {* fun s → I s ∧ B s *} (S) {* I *})
      (hP : ∀s, P s → I s) (hQ : ∀s, ¬ B s → I s → Q s) :
    {* P *} (Stmt.invWhileDo I B S) {* Q *} :=
  while_intro’ I hS hP hQ
```

We can use Lean’s metaprogramming framework to define a simple VCG. First, we introduce a constant called Stmt.invWhileDo that carries a user-supplied invariant I in addition to the loop condition B and the body S:

```txt
def Stmt.invWhileDo (I B : State → Prop) (S : Stmt) : Stmt :=
  Stmt.whileDo B S
```

We provide two Hoare rules for the construct: a backward rule and a bidirectional rule. Both are justified in terms of the bidirectional while\_intro’ rule:

The above rules simply use the invariant annotation as their invariant. When using the framework, we must be careful to annotate all while loops with suitable invariants. If we specify a wrong invariant, we will face unprovable subgoals, indicating that we must revise the invariant.

The code of the VCG is fairly concise:

```txt
def matchPartialHoare : Expr → Option (Expr × Expr × Expr)
  | (Expr.app (Expr.app (Expr.app
       (Expr.const ’ ’ PartialHoare _) P) S) Q) =>
    Option.some (P, S, Q)
   _ =>
    Option.none

partial def vcg : TacticM Unit :=
  do
    let goals ← getUnsolvedGoals
    if goals.length != 0 then
      let target ← getMainTarget
      match matchPartialHoare target with
      | Option.none           => return
      | Option.some (P, S, Q) =>
        if Expr.isAppOfArity S ’ ’ Stmt.skip 0 then
          if Expr.isMVar P then
            applyConstant ’ PartialHoare.skip_intro ’
          else
            applyConstant ’ PartialHoare.skip_intro’ ’
        else if Expr.isAppOfArity S ’ Stmt.assign ’ 2 then
          if Expr.isMVar P then
            applyConstant ’ PartialHoare.assign_intro ’
          else
```

```ocaml
            applyConstant ’ ’ PartialHoare.assign_intro
        else if Expr.isAppOfArity S ’ ’ Stmt.seq 2 then
          andThenOnSubgoals
            (applyConstant ’ PartialHoare.seq_intro’ ’ ) vcg
        else if Expr.isAppOfArity S ’ Stmt.ifThenElse ’ 3 then
          andThenOnSubgoals
            (applyConstant ’ ’ PartialHoare.if_intro) vcg
        else if Expr.isAppOfArity S ’ ’ Stmt.invWhileDo 3 then
          if Expr.isMVar P then
            andThenOnSubgoals
              (applyConstant ’ ’ PartialHoare.invWhile_intro) vcg
          else
            andThenOnSubgoals
              (applyConstant ’ ’ PartialHoare.invWhile_intro’)
              vcg
        else
          failure

elab "vcg" : tactic =>
  vcg
```

The VCG extracts the first goal’s target and inspects it. If it is a Hoare triple, the VCG inspects its precondition P and statement S. If the precondition is a metavariable (e.g., ?P), the VCG applies a backward rule (via the applyConstant function we defined in Section 8.7) if one exists because this will instantiate the metavariable. Otherwise, a bidirectional rule is used, with an arbitrary variable as its precondition, which can be matched against the target’s precondition. For while loops, we only consider programs that use Stmt.invWhileDo, because in general we cannot guess the invariant programmatically.

The VCG calls itself recursively on all newly emerging subgoals for the compound statements (via the andThenOnSubgoals function we defined in Section 8.7).

= 10.7 Second Program Revisited: Adding Two Numbers <second-program-revisited-adding-two-numbers>

Using the verification condition generator, we can revisit the correctness proof for the ADD program presented above:

```txt
theorem ADD_correct_vcg (n0 m0 : N) :
    {* fun s → s "n" = n₀ ∧ s "m" = m₀ *}
    (ADD)
    {* fun s → s "n" = 0 ∧ s "m" = n₀ + m₀ *} :=
  show {* fun s → s "n" = n₀ ∧ s "m" = m0 *}
     (Stmt.invWhileDo (fun s → s "n" + s "m" = n₀ + m₀)
        (fun s → s "n" ≠ 0)
        (Stmt.assign "n" (fun s → s "n" - 1);
        Stmt.assign "m" (fun s → s "m" + 1)))
     {* fun s → s "n" = 0 ∧ s "m" = n₀ + m0 *} from
  by
    vcg <;>
      aesop
```

First, we use show to annotate the while loop with an invariant. Recall that the show command restates the goal in a computationally equivalent way. Here, we use this facility to replace Stmt.whileDo by Stmt.invWhileDo, which equals Stmt.whileDo by definition. The program and its pre- and postconditions are otherwise the same as in the theorem statement.

We invoke vcg as the first proof step. This will apply all the necessary Hoare rules and leave us with some subgoals, which are no match for aesop.

= 10.8 Hoare Triples for Total Correctness <hoare-triples-for-total-correctness>

So far this chapter’s focus has been on partial correctness. When we state the Hoare triple $\{ sans(P) \} subset.eq \{ sans(Q) \}$ , we claim that the final state will satisfy Q if the program S terminates, but we say nothing when S does not terminate. In particular, we can prove any postcondition for the diverging program while True do skip. This is admittedly too liberal: If you are asked to program a sorting algorithm at an exam, you should certainly not give while True do skip as your answer.

Total correctness is a stronger notion that asserts, in addition to partial correctness, that the program terminates normally. We first focused on partial correctness because it is simpler and because it is a necessary component of total correctness anyway.

The Hoare triples for total correctness have the form \[P\] S \[Q\], with the following intended meaning:

If the precondition P holds before S is executed, the execution terminates normally and the postcondition Q holds in the final state.

For deterministic programs, this can be expressed equivalently as follows:

If the precondition P holds before S is executed, there exists a state in which execution terminates normally and the postcondition Q holds in that state.

Here is an example Hoare triple that is valid:


$ [ mono(i) <= mono(1 o) ] mono(w h i l e i) < mono(1 o d o i) : = mono(i) mono(1) [ mono(i) = mono(1 o) ] $


For the WHILE language, the distinction between partial and total correctness only concerns while loops (and programs containing them). The Hoare rule for while must now be annotated by a variant v—a natural number that decreases by one or more with each iteration:


$ frac(sans([ P and B and v = v _ ( 0 ) ] S) sans([ P and v < v _ ( 0 ) ]), sans([ P ] w h i l e B d o S) sans([ P and not B ])) sans(W H I L E not V A R) $


Here, $nabla _ ( Theta )$ is a logical variable that freezes $v ^ ( ' ) s$ initial value and whose scope is the entire premise, whereas v is a mathematical variable (like P, B, and S). For the example above, we could take 10 - i as the variant (or $5 0 - i 0 r 1 0 2 4 - i times i$

Consider an execution $s _ ( 0 ) , s _ ( 1 ) , dots.h , s _ ( n - 1 ) , s _ ( n )$ corresponding to n loop iterations, as in Section 10.2. The following conditions will hold:


$ ( sans(P s) _ ( sans(o) ) ) & ( sans(P s) _ ( mono(1) ) and sans(B s) _ ( mono(1) ) ) & ( dots.c ) & ( sans(P s) _ ( sans(n - 1) ) and sans(B s) _ ( sans(n - 1) ) ) & ( sans(P s) _ ( sans(n) ) and not sans(B s) _ ( sans(n) ) ) \ ( sans(v s) _ ( sans(o) ) ) & ( > ) & ( sans(v s) _ ( mono(1) ) ) & ( > ) & ( dots.c ) & ( > ) & ( sans(v s) _ ( sans(n - 1) ) ) & ( > ) & ( sans(v s) _ ( sans(n) ) ) $


The theory of Hoare triples for total correctness is developed in this chapter’s exercise sheet.
