#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "11. Denotational Semantics", is-chapter: true)

We now review a third way to specify the semantics of a programming language: denotational semantics. A denotational semantics directly specifies the meaning of programs as a mathematical object. If an operational semantics corresponds to an idealized interpreter and a Hoare logic corresponds to an idealized verifier, then a denotational semantics corresponds to an idealized compiler: a compiler that translates the source program not to assembly language but directly to mathematics.

The core of this chapter is modeled closely after Chapter 11 of Concrete Semantics: With Isabelle\/HOL \[23\].

= 11.1 Compositionality <compositionality>

A denotational semantics defines the meaning of each program as a mathematical object. Abstractly, it can be viewed as a function


$ [ ] : ( s y n t a x ) -> ( s e m a n t i c s ) $


A key property of denotational semantics is compositionality: The meaning of a compound statement should be defined in terms of the meaning of its components. Consider the straightforward definition


$ [ [ sans(S) ] = l e f t \{ (sans(s), sans(t)) mid (sans(S), sans(s)) ==> sans(t) r i g h t \} ] $


in terms of the big-step semantics (⇒⇒■ ). This definition specifies the desired semantics, but it does not qualify as a denotational semantics due to the lack of compositionality: The meaning of the compound statements (sequential composition, if–then–else, and while) is given directly, without using the denotation of their components.

A fully compositional definition allows us to reason equationally about programs, which is often more convenient than using the introduction, elimination, and inversion principles of ⇒⇒■ . In essence, we want structurally recursive equations of the form


$ ( ( ( ( ( ( ( ( ( ( ( ( ( ( ( ( ( ( b e g dots )))))))))))))))))) $


with no occurrences of s and τ in the right-hand sides except as arguments to \[ \]. An evaluation function for arithmetic expressions


$ sans(e v a l) : u n d e r b r a c e ( sans(A E x p) ) _ ( sans(s y n t a x) ) -> u n d e r b r a c e ( ( sans(S t r i n g) -> ZZ ) -> ZZ ) _ ( sans(s e m a n t i c s) ) . $


satisfying equations such as


$ mono(e v a l) ( mono(A E x p . a d d ~ e _ ( 1 ) ~ e _ ( 2 )) ) mono(e n v) = mono(e v a l ~ e _ ( 1 ) ~ e n v) + mono(e v a l ~ e _ ( 2 ) ~ e n v) $


is a denotational semantics, because the semantics of AExp.add $sans(e) _ ( 1 ) sans(e) _ ( 2 )$ is defined in terms of the semantics of $bold(e _ ( 1 ))$ and $sans(e) _ ( 2 )$

Denotational semantics are a natural match for arithmetic expressions and also for functional programs. Now we want a convenient denotational semantics for imperative programs. Because of while loops, which are not guaranteed to terminate, we need to develop some additional mathematical notions to reach the point where we can formulate the desired semantics.

= 11.2 A Relational Denotational Semantics <a-relational-denotational-semantics>

Denotational semantics for deterministic languages are normally given as a function from prestate to poststate, but relations are more general and more convenient to manipulate. We present a relational denotational semantics.

A denotational semantics of a program will be a mathematical object of type Set (State × State). The relational approach was also used for the big-step semantics, which took the form of a predicate of type State → State → Prop. These two types are isomorphic, but Set $alpha _ ( r )$ defined as α → Prop, supports many useful operations and notations, such as $emptyset , union , inter , in ,$ and $\{ dots.h mid dots.h \}$ (Section 7.7).

Our semantics is called denote, with as syntactic sugar. We start with the first four equations of the definition, while keeping while for later:

```scala
def denote : Stmt → Set (State × State)
  | Stmt.skip            => Id
  | Stmt.assign x a      => {(s, t) | t = s[x → a s]}
  | Stmt.seq S T         => denote S  denote T
  | Stmt.ifThenElse B S T =>
    (denote S  B) ∪ (denote T 」 (fun s  ¬ B s))
```

The skip statement is interpreted as the identity relation over states—i.e., the set of all tuples of the form (s, s). This captures the desired semantics of skip: The poststate is always identical to the prestate.

The semantics of assignment is the set of tuples where the second component reflects the result of the assignment.

The semantics of sequential composition is elegantly expressed as a relational composition $b i g c i r c ,$ which is defined by the equation


$ bold(r) _ ( 1 ) circle.tiny bold(r) _ ( 2 ) = \{ ( sans(a) , sans(c) ) mid exists sans(b) , ( sans(a) , sans(b) ) in bold(r) _ ( 1 ) and ( sans(b) , sans(c) ) in bold(r) _ ( 2 ) \} $


The semantics of an if–then–else statement is given as the union of the semantics of the two branches, restricted to include only the tuples whose first component makes the Boolean condition true or false, depending on the branch. The

restriction operator is defined by


$ upright(r) d o w n a r r o w upright(P)= l e f t \{ (upright(a), upright(b)) mid (upright(a), upright(b)) in upright(r) and upright(P) upright(a) r i g h t \} $


Note two degenerate cases: If $sans(P) : = ( sans(f u n \_ t r u e) )$ , then $bold(r) r f l o o r bold(P) = bold(r) ,$ , and if P := (fun \_→ False), then $( upright(~ ~ r ~) _ ( p e r p ) upright(~ ~ P ~) = emptyset . )$

The difficulties arise when we try to define the semantics of while loops. We would like to write

```scala
| Stmt.whileDo B S    =>
  ((denote S  denote (Stmt.whileDo B S)) B)
  ∪ (Id 」 (fun s → ¬ B s))
```

but this is ill-founded due to the recursive call on Stmt.whileDo B S. We need something else. What we are looking for on the right-hand side is some term X that satisfies the equation


$ ( X ) = ( ( d e n o t e S b i g c i r c X ) d o w n a r r o w B ) union ( I d d o w n a r r o w ( f u n s |-> not B s ) ) $


We are looking for what mathematicians call a fixpoint. The next four sections are concerned with building an operator lfp that computes the fixpoint for a given equation. Using lfp, we will be able to define the semantics of while loops by

```txt
| Stmt.whileDo B S   =>
  lfp (fun X → ((denote S  X)  B)
   ∪ (Id 」(fun s → ¬ B s)))
```

= 11.3 Fixpoints <fixpoints>

A fixpoint (or fixed point) of f is a solution for X in the equation


$ X = f X $


In general, fixpoints may not exist at all for some f; for example, if f := Nat.succ, then there exists no value X such that X = Nat.succ X. There may also be several fixpoints; for example, if $f := ( op("train") x |-> x )$ , then any X is a solution of X = (fun $x |-> x x = x.$ Under some conditions on f, a unique least fixpoint and a unique greatest fixpoint are guaranteed to exist.

Consider the following fixpoint equation, where $sans(X) : NN -> sans(P r o p) ;$


$ sans(X) = ( sans(f u n n) : NN |-> sans(n) = circle.tiny or ( exists sans(m) : NN , sans(n) = sans(m) + sans(Pi) _ ( 2 ) and sans(X) sans(m) ) ) $


This equation is the β-reduced variant of an equation with the right format:


$ chi = o v e r b r a c e ( ( mono(f u n) ( mono(P) : NN -> mono(P r o p) ) ( mono(n) : NN ) |-> mono(n) = mono(o) or ( exists mono(m) : NN , mono(n) = mono(m) + mono(2) and mono(P) mono(m) ) ) ) ^ ( mono(f) ) times $


A solution is X := Even, the predicate that characterizes the even natural numbers. Recall that we proved the inversion rule


$ sans(E v e n n) <-> sans(n) = circle.tiny or ( exists sans(m) : NN , sans(n) = sans(m) + sans(2) and sans(E v e n) sans(m) ) $


in Section 6.5. It turns out that Even is the only fixpoint. In general, the least and greatest fixpoint may be different. Consider the equation


$ X = ( op(" sans(f u n) ") sans(P) |-> sans(P) ) X $


for $sans(X) : NN -> sans(P r o p)$ . The least fixpoint is fun $sans(Sigma) _ ( - ) |-> sans(F a l s e)$ and the greatest fixpoint is fun \_ True. By convention, we have False \< True and thus $( sans(f u n) _ ( \_ ) |-> sans(F a l s e) _ ( \_ ) ) <$ $( sans(f u n \_) |-> sans(T r u e) )$ . Similarly, $emptyset < w i d e h a t ( sans(u) ) sans(S e t)$ .univ α for any inhabited type α.

For the semantics of while loops, X will have type Set $mono(( S t a t e times S t a t e ))$ of relations between states, and f will correspond to either taking one extra iteration of the loop (if the condition B is true) or the identity (if B is false).

Which fixpoint should we use for the semantics of while? Whereas the greatest fixpoint would also allow cyclic and diverging executions, the least fixpoint allows only finite (but possibly unbounded) executions. Hence we choose the least fixpoint.

= 11.4 Monotone Functions <monotone-functions>

We claimed above that the least and greatest fixpoints are guaranteed to exist under some conditions on f. It is time to make this more precise. Let α and β be arbitrary types, each equipped with a partial order $<= ,$ The function $( sans(f) ) : alpha -> beta$ is monotone if $( sans(a) ) <= ( sans(b) ) -> ( sans(f) ) ( sans(a) ) <= ( sans(f) )$ b for all a, b. The function f : Set α → Set α admits least and greatest fixpoints if f is monotone.

Many operations on sets (e.g., union ∪), relations (e.g., composition $t e x t c i r c l e d (o) j$ and functions (e.g., the identity function fun $( sans(x) ) |-> ( sans(x) ) _ ( p m b ( r ) )$ the constant function fun $bold(nabla) _ ( - ) |-> bold(k) _ ( bold(r) )$ composition ◦) are monotone or preserve monotonicity. Of course, not all functions are monotone. Here is an example of a nonmonotone function f on Set $alpha _ ( r )$ with $subset.eq sans(a s)$ the partial order:


$ sans(f) sans(A) = ( sans(i) sans(f) sans(A) = emptyset sans(t h e n) sans(S e t) sans(. u n i v) sans(e l) sans(s e) emptyset ) $


If α is inhabited, we have $emptyset subset.eq ( sans(S e t . u n i v) )$ but f ∅ = Set.univ $f _ ( theta ) = f _ ( upright(S e t) ) dot upright(u n i v)$

= 11.5 Complete Lattices <complete-lattices>

To define lfp for sets (including relations), we need two operations: subset $subset.eq$ : Set α → Set α → Prop and big intersection $inter.big : ( ( S e t ) ) ( ( ( S e t ) ) ( p m b ( alpha ) ) ) -> ( ( S e t ) ) ( p m b ( alpha ) ) _ ( p m b ( r ) )$ which can be defined as


$ inter.big sans(X) = \{ sans(a) mid forall sans(A), sans(A) in sans(X) -> sans(a) in sans(A) \} $


If X is a finite set $\{ A _ ( 1 ) , dots.h , A _ ( n ) \}$ , then $inter.big X = A_(1) inter dots.c inter A_(n).$

We can define lfp more generally so that it works not only with sets but with any instance of the algebraic structure called a complete lattice. A complete lattice consists of

+ a type α;
+ a partial order $<= : alpha -> alpha ->$ Prop (i.e., a reflexive, antisymmetric, and transitive binary predicate);
+ an operator $t e x t s t y l e product : ( sans(S e t) ) ~ ( p m b ( alpha ) ) -> ( p m b ( alpha ) ) _ ( p m b ( r ) )$ called the infimum.

The operator satisfies the following two conditions:

+ A is a lower bound of $sans(A) sans(:) product sans(A) <= sans(b)$ for all $sans(b) in sans(A) _ ( r ) ^ ( s t a r )$
+ A is a greatest lower bound: $( sans(b) ) <= product ( sans(A) )$ for all b such that ∀a, $( sans(a) ) in ( sans(A) ) -> ( sans(b) ) <= ( sans(a) )$ Together, conditions 1 and 2 ensure that A is the unique greatest lower bound.

The lattice operators ≤ and generalize ⊆ : Set α → Set α → Prop and ∩ : Set (Set α) → Set α. Be aware that A need not be in A. For example, an open interval \]a, b\[ over R has infimum $a in.not ] a , b [ .$ . The infimum of a set is a generalization of the notion of minimal element.

Here are some examples of complete lattices:

Set α with respect to ⊆ and ∩ for all types α;

Prop with respect to → and fun A → ∀a ∈ A, a;

ENat := N ∪ {∞} with respect to ≤ and a suitable infimum operator;

EReal := R ∪ {- ∞, ∞} with respect to ≤ and a suitable infimum operator.

If α is a complete lattice, then $beta -> alpha$ is also a complete lattice. If α and β are complete lattices, then $alpha times beta$ is also a complete lattice. In both cases, ≤ and are defined componentwise.

Here are some nonexamples of complete lattices: $NN , ZZ , QQ ,$ and R with respect $( frak( t o ) ) <= ,$ The issue is that there is no greatest element to assign to Ø. Another nonexample is ERat : = Q ∪{- ∞, ∞}, because {q | 2 \< q \* q} = sqrt 2 is not in ERat.

In Lean, it is natural to represent complete lattices using type classes:

```txt
class CompleteLattice (α : Type)
  extends PartialOrder α : Type where
  Inf : Set α → α
  Inf_le : ∀A b, b ∈ A → Inf A ≤ b
  le_Inf : ∀A b, (∀a, a ∈ A → b ≤ a) → b ≤ Inf A
```

The type Set α is an instance of the type class:

```txt
instance Set.CompleteLattice {α : Type} :
  CompleteLattice (Set α) :=
  { @Set.PartialOrder α with
    Inf         := fun X → {a | ∀A, A ∈ X → a ∈ A}
    Inf_le      := by aesop
    le_Inf      := by aesop }
```

= 11.6 Least Fixpoint <least-fixpoint>

Using complete lattices, we can define the least fixpoint operator:

$( l f p f ) = product \{ x mid f x <= x \}$

In Lean:

```txt
def lfp {α : Type} [CompleteLattice α] (f : α → α) : α :=
  CompleteLattice.Inf {a | f a ≤ a}
```

The Knaster–Tarski theorem,1 which we briefly mentioned in Section 6.1, gives us the following properties for any monotone function f on a complete lattice:

1#link("https://en.wikipedia.org/wiki/Knaster-Tarski_theorem")[https:\/\/en.wikipedia.org\/wiki\/Knaster-Tarski\_theorem]

lfp f is a fixpoint: lfp f = f (lfp f);

lfp f is smaller than any other fixpoint: X = f X → lfp f ≤ X.

= 11.7 A Relational Denotational Semantics, Continued <a-relational-denotational-semantics-continued>

With lfp, we can fulfill our promise and complete the definition of the denotational semantics of WHILE programs:

```txt
| Stmt.whileDo B S   =>
  lfp (fun X → ((denote S  X)  B)
   ∪ (Id 」(fun s → ¬ B s)))
```

To validate our definition, we can prove the following connection between the denotational and the big-step semantics:

```txt
theorem denote_Iff_BigStep (S : Stmt) (s t : State) :
    (s,t) ∈ [s∏ ↔(S,s) ⇒ t
```

For the proof, we refer to Chapter 11 of Concrete Semantics: With Isabelle\/HOL \[23\] or to the demonstration file accompanying this chapter.

= 11.8 Application to Program Equivalence <application-to-program-equivalence>

Based on the denotational semantics, we introduce a notion of program equivalence. Two programs are equivalent if they have the same semantics:

```txt
def DenoteEquiv (S1 S2 : Stmt) : Prop :=
  [s₁] =[S₂]
```

We write S1 ~ S2 as an abbreviation for DenoteEquiv $S _ ( 1 ) S _ ( 2 )$ . It is easy to see that ~ is an equivalence relation.

Program equivalence can be used to replace a subprogram in a larger program with another subprogram if they have the same semantics. This is achieved by the following congruence rules:

```verilog
theorem DenoteEquiv.seq_congr {S1 S2 T1 T2 : Stmt}
      (hS : S1 ~ S2) (hT : T1 ~ T2) :
    S1; T1 ~ S2; T2 :=
  by
    simp [DenoteEquiv, denote] at *
    simp [*]

theorem DenoteEquiv.if_congr {B} {S1 S2 T1 T2 : Stmt}
      (hS : S1 ~ S2) (hT : T1 ~ T2) :
    Stmt.ifThenElse B S1 T1 ~ Stmt.ifThenElse B S2 T2 :=
  by
    simp [DenoteEquiv, denote] at *
    simp [*]

theorem DenoteEquiv.while_congr {B} {S1 S2 : Stmt}
      (hS : S1 ~ S2) :
    Stmt.whileDo B S1 ~ Stmt.whileDo B S2 :=
```

= 11.8. Application to Program Equivalence <application-to-program-equivalence-1>

```tcl
by
  simp [DenoteEquiv, denote] at *
  simp [*]
```

A congruence rule is a theorem that lifts an equivalence relation over some context (here, ~ over sequential composition, if–then–else, and while).

Notice how the denotational semantics leads to short proofs by rewriting. This should not be surprising, given that it is designed to be equational and compositional. If we had used the big-step semantics as the basis for program equivalence instead, these proofs would have been much more complicated.

We can now prove simple programs equivalent by equational reasoning:

```txt
theorem DenoteEquiv.skip_assign_id {x} :
    Stmt.assign x (fun s → s x) ∼ Stmt.skip :=
  by simp [DenoteEquiv, denote, Id]
```

```txt
theorem DenoteEquiv.seq_skip_left {S} :
    Stmt.skip; S ~ S :=
  by simp [DenoteEquiv, denote, Id, comp]
```

```txt
theorem DenoteEquiv.seq_skip_right {S} :
    S; Stmt.skip ~ S :=
  by simp [DenoteEquiv, denote, Id, comp]
```

We defined the semantics of while using the lfp operator, but who knows whether monotonicity—which guarantees the existence of a least fixpoint—is met? To quell such doubts, we prove the following theorem:

```txt
theorem DenoteEquiv.if_seq_while {B S} :
    Stmt.ifThenElse B (S; Stmt.whileDo B S) Stmt.skip
    ~ Stmt.whileDo B S :=
  by
    simp [DenoteEquiv, denote]
    apply Eq.symm
    apply lfp_eq
    apply Monotone_while_lfp_arg
```

The theorem gives us a convenient way to expand or contract one iteration of a loop. The second apply invokes the theorem lfp\_eq : lfp f = f (lfp f), stating that lfp is a fixpoint. The last step applies a theorem to convince Lean that lfp’s argument is monotone. That theorem’s proof is rather monotonous:

```txt
theorem Monotone_while_lfp_arg (S B) :
    Monotone (fun X → [S  X  B ∪ Id 」 (fun s → ¬ B s)) :=
  by
    apply Monotone_union
     apply SorryTheorems.Monotone_restrict
      apply SorryTheorems.Monotone_comp
       exact Monotone_const
       exact Monotone_id
     apply SorryTheorems.Monotone_restrict
      exact Monotone_const
```

= 11.9 A Simpler Approach Based on an Inductive Predicate <a-simpler-approach-based-on-an-inductive-predicate>

Lean’s inductive predicates correspond to least fixpoints, but they are built into Lean’s logic (the calculus of inductive constructions), without using a fixpoint operator like lfp. Most of this section was dedicated to the construction of an lfp operator. Could we have used an inductive predicate instead and saved ourselves this work?

The answer is yes. First, recall that the types Set (State × State) and State → State → Prop are equivalent representations of binary relations in Lean. So we can build the following Awhile predicate, which resembles the reflexive transitive closure but stops when the given condition B turns false:

```ocaml
inductive Awhile (B : State → Prop)
    (r : Set (State × State)) :
  State → State → Prop
where
  | true {s t u} (hcond : B s) (hbody : (s, t) ∈ r)
      (hrest : Awhile B r t u) :
    Awhile B r s u
  | false {s} (hcond : ¬ B s) :
    Awhile B r s s
```

With this operator, the definition of the denotational semantics becomes

```txt
def denoteAwhile : Stmt → Set (State × State)

  | Stmt.whileDo B S     =>
    {st | Awhile B (denoteAwhile S) (Prod.fst st)
       (Prod.snd st)}
```

The Awhile predicate’s introduction rules closely resemble the while rules of the big-step operational semantics. Behind their different façades, operational and denotational semantics are not so dissimilar after all.

*Part IV*

*Mathematics*
