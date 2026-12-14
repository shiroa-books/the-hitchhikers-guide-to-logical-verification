#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "6. Inductive Predicates", is-chapter: true)

Inductive predicates, or inductively defined propositions, are a convenient way to specify functions of type · · · → Prop. They are reminiscent of formal systems (Section 1.3) and of Prolog-style logic programming. But Lean is much more expressive than Prolog, so we need to do some work to establish theorems instead of just running the Prolog interpreter. A possible view of Lean:

Lean = functional programming + logic programming + more logic

= 6.1 Introductory Examples <introductory-examples>

Unless you have been exposed to Prolog or logic programming, you will probably wonder what inductive predicates are and why they are useful. We start by reviewing three examples that demonstrate the variety of uses: even numbers, tennis games, and the reflexive transitive closure.

= 6.1.1 Even Numbers <even-numbers>

Mathematicians often define particular sets as the smallest set that meets some criteria. Consider this definition:

The set E of even natural numbers is defined as the smallest set S closed under the following rules:

+ $sans(O) in S _ ( r ) ^ ( circle.tiny )$
+ for every $k in NN ,$ if $k in S _ ( r )$ then $k + 2 in bb( S ) .$

Such a set exists by the Knaster–Tarski theorem.

(The last sentence is often left implicit.) It is easy to convince ourselves that E contains all the even numbers and only those. Let us put on our mathematician’s hat and prove that 4 is even:

By rule (1), we have $( sans(O) ) in E .$

Hence, by rule (2) (with $k : = 0$ , we have $2 in E .$

Thus, by rule (2) (with $k : = 2$ , we have $m e a s u r e d a n g l e in E _ ( i )$ , as desired.

By contrast, computer scientists might use a formal system consisting of two derivation rules to specify the same set:


$ frac(bold(E) in bold(E), bold(0) in bold(E)) quad 或 quad frac(bold(k) in bold(E), bold(k) + 2 in bold(E)) quad bold(A) bold(D) bold(T) bold(W) bold(0)_(k) $


A proof is then a derivation tree:


$ & overline(overline(underline(bold(O) in E))) quad sans(Z E R O) \ & overline(underline(underline(bold(O) in E))) quad sans(A D D M N O_(0)) \ & overline(underline(underline(bold(O) in E))) quad sans(A D D M N O_(2)) $


The proof is forward if we read it downwards and backward if we read it upwards. Inductive predicates are the logician’s way to achieve the same result. In Lean, instead of a set, we would define a characteristic predicate inductively:

```ocaml
inductive Even : N → Prop where
  | zero : Even 0
  | add_two : ∀k : N, Even k → Even (k + 2)
```

This should look familiar. We have used the same syntax, except with Type instead of Prop, to define inductive types. Inductive types and inductive predicates are provided by the same mechanism in Lean, in accordance with the PAT principle.

The command above defines a unary predicate Even as well as two introduction rules Even.zero and Even.add\_two that can be used to prove goals of the form ⊢ Even . . . . Recall that an introduction rule for a symbol (e.g., Even) is a theorem whose conclusion contains that symbol (Section 4.3). By the PAT principle, Even n can be viewed as a dependent inductive type like Vec α n (Section 5.10), and Even.zero and Even.add\_two as constructors like Vec.nil and Vec.cons.

If we translate the Lean definition back into English, we get something similar to the Knaster–Tarski-style definition above:

The following clauses define the even numbers.

+ 0 is even;
+ any number of the form k + 2 is even, assuming k is even.

Any other number is not even.

It is worth noting that inductively defined symbols have no definition. Thus, we cannot unfold their definition using simp. The only reasoning principles available are introduction and elimination.

As a warm-up exercise, here is a proof of Even 4:

```txt
theorem Even_4 :
    Even 4 :=
  have Even_0 : Even 0 :=
    Even.zero
  have Even_2 : Even 2 :=
    Even.add_two _ Even_0
  show Even 4 from
    Even.add_two _ Even_2
```

For example, the proof term Even.add\_two \_ Even\_0 has type Even (0 + 2), which is syntactically equal to Even 2 up to computation and hence equal from the type checker’s point of view. The underscore stands for 0.

Thanks to the “no junk” guarantee of inductive definitions, Even.zero and Even.add\_two are the only two ways to construct proofs of ⊢ Even . . . . By inspecting the conclusions Even 0 and Even (k + 2), we see that there is no risk of ever proving that 1 is even.

Another way to view the inductive definition above is as follows: The first line introduces a predicate, whereas the second and third lines introduce axioms we want the predicate to satisfy. Accordingly, we could have written

```txt
opaque Even : N → Prop
axiom Even.zero : Even 0
axiom Even.add_two : ∀k : N, Even k → Even (k + 2)
```

replacing inductive by opaque and | by axiom. But this axiomatic version does not give us any information about when Even is false. We cannot use it to prove ¬ Even 1 or ¬ Even 17. For all we know, Even could be true for all natural numbers. In contrast, the inductive definition guarantees that we obtain the least (i.e., the most false) predicate that satisfies the introduction rules Even.zero and Even.add\_two, and provides elimination and induction principles that allow us to prove ¬ Even 1, ¬ Even 17, or ¬ Even (2 \* n + 1).

Why should we bother with inductive predicates when we can define recursive functions? Indeed, the following definition is perfectly legitimate:

```txt
def evenRec : N → Bool
  | 0    => true
  | 1    => false
  | k + 2 => evenRec k
```

Each style has its strengths and weaknesses. The recursive version forces us to specify a false case (the second equation), and it forces us to worry about termination. On the other hand, because it is equational and computational, it works well with rfl, simp, \#eval, and \#reduce. The inductive version is arguably more abstract and elegant. Each introduction rule is stated independently. We can add or remove rules without having to think about termination or executability.

Yet another way to define Even is as a nonrecursive definition, using the modulo operator (%):

```txt
def evenNonrec (k : N) : Prop :=
  k % 2 = 0
```

Mathematicians would likely prefer this version. But the inductive version is a convenient “Hello, World!” example that resembles many realistic inductive definitions. It might be a toy, but it is a useful toy.

= 6.1.2 Tennis Games <tennis-games>

Transition systems consists of transition rules that connect a “before” and an “after” state. As a specimen of a transition system, we consider the possible transitions in a game of tennis, starting from 0–0 (“Love all”). Tennis games are also a toy, but in Chapter 9, we will define the semantics of an imperative programming language as a transition system in a similar style.

The scoring rules for tennis from the International Tennis Federation’s Rules of Tennis are reproduced below.

A standard game is scored as follows with the server’s score being called first:

```txt
No point    – “Love”
First point – “15”
Second point – “30”
Third point – “40”
Fourth point – “Game”
```

except that if each player\/team has won three points, the score is “Deuce.” After “Deuce,” the score is “Advantage” for the player\/team who wins the next point. If that same player\/team also wins the next point, that player\/team wins the “Game”; if the opposing player\/team wins the next point, the score is again “Deuce.” A player\/team needs to win two consecutive points immediately after “Deuce” to win the “Game.”

We first define an inductive type to represent scores:

```ocaml
inductive Score : Type where
  | vs      : N → N → Score
  | advServ : Score
  | advRecv : Score
  | gameServ : Score
  | gameRecv : Score
```

A score such as 30–15 is represented as Score.vs 30 15, which we will also write in infix notation as 30–15. We ignore some of the most frivolous aspects of the scoring rules, writing 0 for “Love” and 40–40 for “Deuce.” If we wanted to, we could introduce aliases such as def love : N := Score.vs 0 0.

The next stage is to introduce a binary predicate Step that determines whether a transition is possible:

```ocaml
inductive Step : Score → Score → Prop where
 | serv_0_15     : ∀n, Step (0–n) (15–n)
  | serv_15_30   : ∀n, Step (15–n) (30–n)
  | serv_30_40   : ∀n, Step (30–n) (40–n)
 | serv_40_game : ∀n, n < 40 → Step (40–n) Score.gameServ
  | serv_40_adv : Step (40–40) Score.advServ
  | serv_adv_40 : Step Score.advServ (40–40)
  | serv_adv_game : Step Score.advServ Score.gameServ
  | recv_0_15    : ∀n, Step (n–0) (n–15)
  | recv_15_30   : ∀n, Step (n–15) (n–30)
  | recv_30_40   : ∀n, Step (n–30) (n–40)
 | recv_40_game : ∀n, n < 40 → Step (n–40) Score.gameRecv
 | recv_40_adv : Step (40–40) Score.advRecv
  | recv_adv_40 : Step Score.advRecv (40–40)
  | recv_adv_game : Step Score.advRecv Score.gameRecv
```

Let s t abbreviate Step s t. A game is a chain $( S _ ( o ) ) l e a d s t o ( S _ ( 1 ) ) l e a d s t o ( S _ ( 2 ) ) l e a d s t o dots.c l e a d s t o ( S _ ( n ) )$ where $s _ ( 0 ) = 0 - 0$ and no transition is possible from $S _ ( n ) .$ The predicate allows nonsensical transitions such as $1 5 - 9 9 s i m 3 0 - 9 9$ , but since the score 15–99 cannot be reached from 0–0, these transitions are harmless.

Equipped with a formal definition, we can ask, and formally answer, questions such as: Do games have a maximal length? How many different final scores are possible? Is the score 15–99 reachable from “Love $sans(a l l) upright(( '' ? ))$ And can the score ever return to 0–0? Let us use Lean to disprove the last claim:

```txt
theorem no_Step_to_0_0 (s : Score) :
    ¬ S ～ 0-0 : =
  by
    intro h
    cases h
```

The diagram below summarizes which scores are reachable from which scores:

#image("/images/inline-004.jpg", alt: "")

= 6.1.3 Reflexive Transitive Closure <reflexive-transitive-closure>

As a particularly useful application of inductive predicates, consider the reflexive transitive closure $r ^ ( * )$ of a binary relation r. Informally, $r ^ ( * )$ is the relation that represents zero or more steps of r. For example, if r corresponds to taking one transition in a transition system (e.g., an automaton), then $r ^ ( * )$ corresponds to taking any number of steps, including zero. For a more concrete example, consider the following:


$ bold(r) & = \{ (1,2), (2,4), (4,8) \} \ bold(r)^* & = \{ (bold(n), bold(n)) mid bold(n) in NN \} union \{ (1,2), (1,4), (1,8), (2,4), (2,8), (4,8) \} . $


The star (∗) operator is often defined rigorously as a formal system:


$ frac((a"," b) in r, (a"," b) in r^*) quad " RASE " quad frac((a"," b) in r^*, (a"," c) in r^*) quad " RRMS " $


These rules define $r ^ ( * )$ as the smallest relation that contains r (by Base) and that is reflexive (by Refl) and transitive (by Trans). If we wanted to define the transitive closure r+instead, we would simply omit the Refl rule. If we wanted the reflexive symmetric closure, we would replace the Trans rule by a Symm rule. With a formal system, we simply declare the properties we want to be true, without giving a thought to termination or executability.

It is straightforward to translate the above derivation rules into the introduction rules of an inductive predicate:

```txt
inductive Star {α : Type} (R : α → α → Prop) : α → α → Prop
where
  | base (a b : α) : R a b → Star R a b
  | refl (a : α) : Star R a a
  | trans (a b c : α) : Star R a b → Star R b c → Star R a c
```

We represent relations as binary predicates rather than sets of pairs, writing R a b for (a, b) ∈ R. Relations and predicates are interchangeable, but predicates are often more convenient to use in a proof assistant. The reflexive transitive closure of R is written Star R. Notice that a, b, and c are declared as parameters of the introduction rules, on the left of the colons. We could also have written

```txt
| base : ∀a b : α, R a b → Star R a b
```

or at the other extreme

```txt
| base (a b : α) (hab : R a b) : Star R a b
```

All these forms are logically and operationally equivalent. The general format of inductive predicates is as follows:

```txt
inductive predicate-name (params1 : type1) . . . (paramsk : typek) :
  typek+1 → · · · → typek+p → Prop where
  | rule-name1 (params11 : type11) . . . (params1m : type1m ) :
     proposition1

  | rule-namen (paramsn1 : typen1) . . . (paramsnmn : typenmn ) :
     propositionn
```

where the conclusion of each propositionj must be an application of the defined predicate predicate-name to some arguments. These arguments may be arbitrary terms; they do not need to be constructor patterns. We can also use curly braces { } instead of parentheses ( ) if we want to make the arguments corresponding to the parameters implicit.

The above definition of Star is truly elegant. If you still doubt this, try implementing it as a recursive function:

```txt
def starRec {α : Type} (R : α → α → Bool) :
   α → α → Bool :=
```

To summarize, each introduction rule of an inductive predicate P consists of the following components, from left to right:

a name;

variables that may appear in the rule;

zero or more conditions that must be fulfilled, which may apply P recursively;

an application of P to some arguments, forming a pattern.

= 6.2. Logical Symbols <logical-symbols>

Accordingly, for rule Star.base, the pattern is Star R a b, the condition is R a b, and the variables are a and b.

= 6.1.4 A Nonexample <a-nonexample>

Not all inductive definitions admit a least solution. The simplest nonexample is

```txt
-- fails
inductive Illegal : Prop where
  | intro : ¬ Illegal → Illegal
```

If Lean accepted this definition, we could use it to prove the equivalence Illegal ↔ ¬ Illegal, from which we could easily derive False. Fortunately, Lean rejects the definition:

```txt
arg #1 of ’Illegal.intro’ has a non positive occurrence of
the datatypes being declared
```

The nonpositive occurrence it complains about is the occurrence of Illegal under a negation. Mathematicians would reject the definition on the ground that the monotonicity condition of the Knaster–Tarski theorem is not satisfied.

= 6.2 Logical Symbols <logical-symbols-1>

Although Even is the first openly inductive predicate in this guide, the earlier chapters already presented other inductive predicates clandestinely. The very first of these was equality (=), introduced in Chapter 2, followed by the logical symbols ∧, ∨, ↔, ∃, True, and False. Their definitions are worth studying closely:

```txt
inductive And (a b : Prop) : Prop where
  | intro : a → b → And a b

inductive Or (a b : Prop) : Prop where
  | inl : a → Or a b
  | inr : b → Or a b

inductive Iff (a b : Prop) : Prop where
  | intro : (a → b) → (b → a) → Iff a b

inductive Exists {α : Type} (P : α → Prop) : Prop where
  | intro : ∀a : α, P a → Exists P

inductive True : Prop where
  | intro : True

inductive False : Prop where

inductive Eq {α : Type} : α → α → Prop where
  | refl : ∀a : α, Eq a a
```

(Strictly speaking, in Lean, some of the above definitions are actually structures and not inductive predicates, but the difference is superficial. As we saw in Section 5.5, structures are essentially single-constructor inductive predicates with some syntactic sugar.)

The traditional notations ∃x : α, P and x = y are syntactic sugar for Exists (fun x : α → P) and Eq x y. Notice how fun acts as an all-purpose binder. Notice also that there is no constructor for False. There are no proofs of False, just like there is no proof of Even 1. With inductive predicates, we state only the rules we want to be true.

The symbol ∀, including its special case →, is built directly into the logic and is not defined as an inductive predicate. Nor does it have explicit introduction or elimination rules. The introduction principle is the anonymous function fun x \_, and the elimination principle is function application \_ u.

As for any inductive predicates, only the introduction rules are specified. The elimination rules presented in Sections 3.3 and 3.4 must be derived manually.

= 6.3 Rule Induction <rule-induction>

In the same way that we can perform an induction on a term of inductive type, we can perform an induction on a proof of an inductive predicate. For example, given the goal h : Even n ⊢ P n, we can invoke induction h and get two subgoals, for Even.zero and Even.add\_two. This is called induction on the structure of the derivation of h or simply rule induction, because the induction is on the predicate’s introduction rules (i.e., the constructors of the proof term).

There are two ways to look at rule induction: the “least-predicate-such-that view” and the “PAT view.” To understand the least-predicate-such-that view, recall that an inductive definition introduces a symbol as the least (i.e., the most false) predicate satisfying the introduction rules. Accordingly, Even is the least predicate Q such that the properties Q 0 and ∀k, Q k → Q (k + 2) hold. Therefore, if we can show that P 0 and ∀k, P k → P (k + 2) hold for some predicate P, then P is either Even itself or greater than (i.e., more true than) Even. As a result, Even n implies P n, which is exactly what we need to prove the goal h : Even n ⊢ P n.

The least-predicate-such-that view gives a nice intuitive account of rule induction that can be used in informal arguments, such as the following proof that Even n implies n % 2 = 0 for all n:

The proof is by rule induction on the hypothesis Even n.

Case Even.zero: We must show 0 % 2 = 0. This follows by computation.

Case Even.add\_two k: The induction hypothesis is k % 2 = 0. We must show (k + 2) % 2 = 0. This follows by basic arithmetic reasoning. ⊓⊔

The Lean proof has the same structure:

```txt
theorem mod_two_Eq_zero_of_Even (n : N) (h : Even n) :
    n % 2 = 0 :=
  by
    induction h with
    | zero           => rfl
    | add_two k hk ih => simp [ih]
```

= 6.3. Rule Induction <rule-induction-1>

The PAT principle gives us another fruitful way to look at rule induction. The key idea is that rule induction on h in a goal such as h : Even n ⊢ P\[h\] is perfectly analogous to structural induction on a value of a dependent inductive type such as Vec α n (Section 5.10). Writing $sans(P) _ ( sans(u) ) [ sans(Gamma) ]$ for the variant of P\[ \] where n is replaced by some term u, we get the subgoals

$( ) & ( ( ) tack.r sans(P _ ( o )) [ sans(E v e n) , sans(z e r o) : sans(E v e n) sans(o) ] ) \ ( sans(k) : NN , sans(h k) : sans(E v e n) sans(k) , mono(i h) : sans(P _ ( k )) [ sans(h k) ] tack.r sans(P _ ( k * 2 )) [ sans(E v e n) , sans(a d d \_ t w o) sans(k) sans(h k) : sans(E v e n) ( sans(k) ast mono(2) ) ] )$

These are effectively the subgoals produced by the induction tactic.

Regardless of the inductive predicate Q, the procedure to compute the subgoals is always the same:

+ Replace h in P\[h\] with each possible introduction rule applied to fresh variables (e.g., Even.add\_two k hk), instantiating n in P\[ \] to make P\[ \] typecorrect. This yields as many subgoals as there are introduction rules.
+ Add these new variables (e.g., k, hk) to the local context.
+ Add induction hypotheses for all new hypotheses that assert Q . . . .

Notice the presence of hk : Even k among the hypotheses above. It was absent in the least-predicate-such-that view and is not essential because it can always be recovered by strengthening P to be of the form Even n ∧ · · ·

In nearly all practical cases, h will not occur in P\[h\]. We can then simply write


$ tack.r sans(P) _ ( sans(o) ) $


$k : N , h k : E v e n k , i h : P _ ( k ) tack.r P _ ( k + 2 )$

In rare cases, h will occur in P\[h\]. Proofs may appear as subterms in arbitrary terms, as we saw when we tried to extract the head of a list in Section 5.7.

Next, we consider the reflexive transitive closure Star R. Given a goal h : Star R x y ⊢ P, rule induction on h produces the following subgoals, where $sans(P) _ ( sans(t) , sans(u) )$ denotes the variant of P where x and y are replaced by t and u, respectively:

```csv
                                                   a b : α, hab : R a b ⊢ Pa,b
                                                                 a : α ⊢ Pa,a
a b c : α, hab : Star R a b, hbc : Star R b c, ihab : Pa,b, ihbc : Pb,c ⊢ Pa,c
```

This is where the “assistant” aspect of “proof assistant” comes into play. One of the key properties of Star is idempotence—applying Star to Star R has no effect. This can be proved as follows in Lean, using rule induction for the → direction of the equivalence:

```txt
theorem Star_Star_Iff_Star {α : Type} (R : α → α → Prop)
      (a b : α) :
    Star (Star R) a b ↔ Star R a b :=
  by
    apply Iff.intro
    intro h
      induction h with
      | base a b hab                 => exact hab
      | refl a                       => apply Star.refl
      | trans a b c hab hbc ihab ihbc =>
```

```txt
   apply Star.trans a b
    exact ihab
    exact ihbc
intro h
 apply Star.base
 exact h
```

We are careful to give intuitive names to the emerging variables. It is easy to get lost in goals containing long, automatically generated names. The cleanup tactics introduced in Section 3.8 can also be of help when we face large goals.

We can state the idempotence property more conventionally in terms of equality instead of as an equivalence:

```txt
@[simp] theorem Star_Star_Eq_Star {α : Type}
      (R : α → α → Prop) :
    Star (Star R) = Star R :=
  by
    apply funext
    intro a
    apply funext
    intro b
    apply propext
    apply Star_Star_Iff_Star
```

The proof uses two theorems that are available because Lean’s logic is classical:

```txt
 funext : (∀x, ?f x = ?g x) → ?f = ?g
propext : (?a ↔ ?b) → ?a = ?b
```

Functional extensionality (funext) states that if two functions yield equal results for all inputs, then the two functions must be equal. Propositional extensionality (propext) states that equivalence of propositions coincides with equality. In these phrases, extensionality means something like “what you see is what you get.” Although these properties may seem obvious, there are some proof assistants built on weaker, intuitionistic logics in which the properties do not generally hold.

We register the theorem Star\_Star\_Eq\_Star as a simp rule, because viewed as a left-to-right rewrite rule, it genuinely replaces a complex term by a simpler term. It is hard to imagine a situation where we would not want simp to rewrite Star (Star . . .) to Star .

For rule induction, we use the induction tactic. For subtle logical reasons that will become clearer in Chapter 12, rule induction by pattern matching and recursion is not allowed.

In Section 5.4, we saw a diagram depicting the interpretation of Bool and Prop side by side. The diagram suggested the existence of an infinite number of propositions, but we now know that there are exactly two propositions: False and True. Here is a revised diagram:

Bool:

#image("/images/inline-005.jpg", alt: "")

#image("/images/inline-006.jpg", alt: "")

Prop:

We see that there are only two propositions, one which has no proofs and one which has a number of proofs. Three proofs are shown in the diagram. We will refine this picture again in Chapter 12.

= 6.4 Linear Arithmetic Tactic <linear-arithmetic-tactic>

= linarith <linarith>

The linarith tactic can be used to prove goals involving linear arithmetic equalities $( = ) ,$ inequalities $( < , > , <= ,)$ , and $>=$ , and disequalities $( != )$ . Linear means that multiplication and division do not occur, or if they do then one of the operands must be a numeric constant. For example, $2 s t a r x < y$ is a linear constraint (which can be rewritten to $x + x < y$ , whereas $x s t a r y < y$ is nonlinear.

= 6.5 Elimination <elimination>

Given an inductive predicate $sans(Q) _ ( sans(r) )$ its introduction rules typically are of the form $forall . dots , dots -> sans(Q) . .$ and can be used to prove goals of the form $tack.r ( Q ) dots.h$ Elimination works the other way around: It extracts information from a theorem or hypothesis $( sans(h) ) : ( sans(Q) ) dots.h$ . Elimination takes many forms: the cases and induction tactics, pattern matching, and elimination rules (e.g., And.left).

Invoked on h $: 0 dots.h ,$ the cases h tactic performs roughly the same rule induction as induction h but without producing any induction hypotheses. We encountered two idioms in Chapter 5 that we can finally analyze.

The first idiom is when h is of the form l = r—i.e., Eq l r (Section 6.2). Suppose the goal is h : $bold(l) = bold(r) tack.r sans(P) [ sans(h) ]$ . The procedure presented in Section 6.3 produces the subgoal


$ sans(a) : alpha tack.r sans(P) _ ( sans(a) , sans(a) ) [ sans(E q . r e f l a : a = a) ] $


in which $sans(P) _ ( sans(t) ) , sans(u) [ sans(tau) ]$ stands for the variant of P\[ \] where l and r are replaced by t and $sans(U) _ ( r )$ respectively. (Strictly speaking, the useless hypothesis h $:a = a$ would also appear in the subgoal.) In practice, P\[h\] would likely not depend on h. Moreover, cases reuses the name l instead of using a different name like a. Thus, we would get


$ frak( l ) : alpha tack.r sans(P) _ ( frak( l ) , frak( l ) ) $


In other words, all occurrences of r in the original goal have been replaced by l. This corresponds to the behavior we observed in Section 5.7.

The second idiom is the tactic cases Classical.em $sans(Q) _ ( sans(r) )$ where Q is a proposition. The Classical.em Q part is a proof term for $sans(Q) or not sans(Q) not sans(i . e . "," 0 r ~ Q ~ ( not ~ Q ))$ (Section 6.2). Then cases is applied to eliminate the $or$ connective. Suppose the goal is $tack.r sans(P) [$ Classical.em Q\]. By the definition of the Or predicate, the new subgoals are


$ ( sans(h Q) : mono(Q) tack.r sans(P) [ mono(O r . i n l) sans(h Q) : mono(Q) or not mono(Q) ] ) \ ( sans(h n Q) : not mono(Q) tack.r sans(P) [ mono(O r . i n r) sans(h n Q) : mono(Q) or not mono(Q) ] ) $


There is no need to modify P because Or.inl hQ and Or.inr hnQ have the same type as Classical.em Q—namely, $( sans(Q) ) or not ( sans(Q) ) .$ In practice, the goal would usually not contain Classical.em Q and be simply $tack.r sans(P) ,$ and we would then have the subgoals


$ ( sans(h) )( sans(Q) ) : ( sans(Q) ) tack.r ( sans(P) ) $



$ sans(h n Q) : not sans(Q) tack.r sans(P) $


Again, this is the behavior we observed in Section 5.7.

In structured proofs, we can use match expressions (Section 5.4) to achieve the same effect as cases. This works well for logical symbols. However, for predicates such as Even and Star, with arguments that evolve through the induction, we end up with dependently typed pattern matching, which is subtle (Section 5.10). It is generally easier to let cases figure out what the subgoals should look like than to pattern-match. We will review an example of both styles below.

It can be useful to expand a hypothesis of the form Q (c . . .), where c is a constructor or some other constant. We can state and prove an inversion rule to support such eliminative reasoning. A typical inversion rule has the form


$ forall mono(x _ ( 1 )) dots mono(x _ ( n )) , mono(Q) ( mono(c) mono(x _ ( 1 )) dots mono(x _ ( n )) ) -> ( exists dots , dots and dots ) or dots or ( exists dots , dots and dots ) $


It can be useful to combine introduction and elimination into a single theorem, which can be used for rewriting both the hypotheses and the targets of goals. The format is the same except for the connective ↔ in the middle:


$ forall mono(x _ ( 1 )) dots mono(x _ ( n )) , mono(Q) ( mono(c) mono(x _ ( 1 )) dots mono(x _ ( n )) ) <-> ( exists dots , dots and dots ) or dots or ( exists dots , dots and dots ) $


An inversion rule for Even is given below:

```ocaml
theorem Even_Iff (n : N) :
    Even n ↔ n = 0 ∨ (∃m : N, n = m + 2 ∧ Even m) :=
  by
    apply Iff.intro
    · intro hn
      cases hn with
      | zero        => simp
      | add_two k hk =>
        apply Or.inr
        apply Exists.intro k
        simp [hk]
     intro hor
      cases hor with
      | inl heq => simp [heq, Even.zero]
      | inr hex =>
        cases hex with
        | intro k hand =>
          cases hand with
          | intro heq hk =>
            simp [heq, Even.add_two _ hk]
```

As usual, the tactical proof is not particularly readable, but we see that introduction rules and the eliminative cases tactic play a major role, for both the logical symbols and the Even predicate. The simp tactic puts the final touches.

If you prefer structured proofs, here is a version of the proof with dependently typed pattern matching on hn : Even n:

```txt
theorem Even_Iff_struct (n : N) :
    Even n ↔ n = 0 ∨ (∃m : N, n = m + 2 ∧ Even m) :=
  Iff.intro
    (assume hn : Even n
```

= 6.6. Further Examples <further-examples>

```ocaml
 match hn with
 | Even.zero        =>
   show 0 = 0 ∨ _ from
    by simp
 | Even.add_two k hk =>
   show _ ∨ (∃m, k + 2 = m + 2 ∧ Even m) from
     Or.inr (Exists.intro k (by simp [*])))
(assume hor : n = 0 ∨ (∃m, n = m + 2 ∧ Even m)
 match hor with
 | Or.inl heq =>
   show Even n from
     by simp [heq, Even.zero]
 | Or.inr hex =>
   match hex with
   | Exists.intro m hand =>
     match hand with
     | And.intro heq hm =>
       show Even n from
         by simp [heq, Even.add_two _ hm])
```

= 6.6 Further Examples <further-examples-1>

Equipped with a better understanding of inductive predicates, we are now ready to review four further applications in turn.

= 6.6.1 Sorted Lists <sorted-lists>

Our first example is a predicate that checks whether a list of natural numbers is sorted in increasing order:

```ocaml
inductive Sorted : List N → Prop where
  | nil : Sorted []
  | single (x : N) : Sorted [x]
  | two_or_more (x y : N) {zs : List N} (hle : x ≤ y)
      (hsorted : Sorted (y :: zs)) :
    Sorted (x :: y :: zs)
```

This definition captures the following mathematical intuition:

The set of sorted lists is defined as the smallest set closed under the following rules:

+ the list \[\] is sorted;
+ given a number x, the list \[x\] is sorted;
+ given two numbers x, y and a list zs, if x ≤ y and y :: zs is sorted, then x :: y :: zs is sorted.

It is always a good idea to test our definitions by trying it on small examples. Is the list \[3, 5\] sorted? It would appear so:

```python
theorem Sorted_3_5 :
    Sorted [3, 5] :=
  by
    apply Sorted.two_or_more
    · simp
     exact Sorted.single _
```

The example uses two of the introduction rules for sorted. A more compact proof follows, using proof terms:

```python
theorem Sorted_3_5_raw :
    Sorted [3, 5] :=
  Sorted.two_or_more _ _ (by simp) (Sorted.single _)
```

The same idea can be used to prove that \[7, 9, 9, 11\] is sorted:

```txt
theorem sorted_7_9_9_11 :
    Sorted [7, 9, 9, 11] :=
  Sorted.two_or_more _ _ (by simp)
    (Sorted.two_or_more _ _ (by simp)
       (Sorted.two_or_more _ _ (by simp)
          (Sorted.single _)))
```

Conversely, we can show that some lists are not sorted. For this, we need elimination:

```asm
theorem Not_Sorted_17_13 :
    ¬ Sorted [17, 13] :=
  by
    intro h
    cases h with
    | two_or_more _ _ hlet hsorted => simp at hlet
```

From the hypothesis that the list \[17, 13\] is sorted, we extract the inequality 17 ≤ 13. The cases tactic silently eliminates the nil and single cases, because they cannot match a two-element list. Then we invoke simp to exploit the impossible hypothesis 17 ≤ 13.

= 6.6.2 Palindromes <palindromes>

Palindromes are lists that read the same from left to right and from right to left. For example, \[a, b, b, a\] and \[a, h, a\] are palindromes. The following inductive predicate is True if and only if the list passed as argument is a palindrome:

```txt
inductive Palindrome {α : Type} : List α → Prop where
  | nil : Palindrome []
  | single (x : α) : Palindrome [x]
  | sandwich (x : α) (xs : List α) (hxs : Palindrome xs) :
    Palindrome ([x] ++ xs ++ [x])
```

The definition distinguishes three cases: (1) \[\] is a palindrome; (2) for any element x, the singleton list \[x\] is a palindrome; (3) for any element x and any palindrome \[y1, . . ., yn\], the list \[x, y1, . . ., yn, x\] is a palindrome.

= 6.6. Further Examples <further-examples-2>

Palindromes are another example where inductive predicates come into their own. The following naive recursive definition cannot work because \[x\] ++ xs ++ \[x\] is not a constructor pattern, and the variable x is repeated:

```txt
-- fails
def palindromeRec {α : Type} : List α → Bool
  | []                => true
  | [_]               => true
  | ([x] ++ xs ++ [x]) => palindromeRec xs
  | _                 => false
```

A correct recursive definition is possible but beyond the scope of this guide. Naturally, the reverse of a palindrome is a palindrome. It is a good exercise:

```scala
theorem Palindrome_reverse {α : Type} (xs : List α)
      (hxs : Palindrome xs) :
    Palindrome (reverse xs) :=
  by
    induction hxs with
    | nil                  => exact Palindrome.nil
    | single x             => exact Palindrome.single x
    | sandwich x xs hxs ih =>
      simp [reverse, reverse_append]
        exact Palindrome.sandwich _ _ ih
```

= Informally: <informally>

The proof is by rule induction on the hypothesis hxs.

Case Palindrome.nil: We must show Palindrome (reverse \[\]). This follows from Palindrome.nil using reverse \[\] = \[\].

Case Palindrome.single x: We must show Palindrome (reverse \[x\]). This follows from Palindrome.single using reverse \[x\] = \[x\].

Case Palindrome.sandwich x xs hxs: We must show Palindrome (reverse (\[x\] ++ xs ++ \[x\])) under the hypothesis (hxs) Palindrome xs. The induction hypothesis is Palindrome (reverse xs). By simplification, it suffices to show Palindrome (\[x\] ++ reverse xs ++ \[x\]). By Palindrome.sandwich, it suffices to show Palindrome (reverse xs), which is exactly the induction hypothesis. ⊓⊔

= 6.6.3 Full Binary Trees <full-binary-trees>

Our third example is based on the type of binary trees introduced in Section 5.8. A binary tree is full if all its nodes have either zero or two children. This can be encoded as an inductive predicate:

```ocaml
inductive IsFull {α : Type} : Tree α → Prop where
  | nil : IsFull Tree.nil
  | node (a : α) (l r : Tree α)
      (hl : IsFull l) (hr : IsFull r)
      (hiff : l = Tree.nil ↔ r = Tree.nil) :
    IsFull (Tree.node a l r)
```

The first case states that the nil tree is a full tree. The second case states that a nonnil tree is a full tree if it has two child trees that are themselves full and that are both nil or both nonnil. The two cases neatly follow the structure of the inductive type, so it is natural to reuse the names nil and node.

The tree that consists of a node with nil trees as children is a full tree. Here is a simple proof:

```txt
theorem IsFull_singleton {α : Type} (a : α) :
    IsFull (Tree.node a Tree.nil Tree.nil) :=
  by
    apply IsFull.node
     exact IsFull.nil
     exact IsFull.nil
    · rfl
```

A somewhat more interesting property of full trees is that fullness is preserved by the mirror operation. Our first proof is by rule induction on ht : IsFull t:

```ocaml
theorem IsFull_mirror {α : Type} (t : Tree α)
      (ht : IsFull t) :
    IsFull (mirror t) :=
  by
    induction ht with
    | nil                             => exact IsFull.nil
    | node a l r hl hr hiff ih_l ih_r =>
      rw [mirror]
        apply IsFull.node
        · exact ih_r
        exact ih_l
        · simp [mirror_Eq_nil_Iff, *]
```

Since IsFull’s definition follows Tree’s definition, it is also reasonable to perform structural induction on the tree t:

```txt
theorem IsFull_mirror_struct_induct {α : Type} (t : Tree α) :
    IsFull t → IsFull (mirror t) :=
  by
    induction t with
    | nil                 =>
      · intro ht
        exact ht
    | node a l r ih_l ih_r =>
      intro ht
        cases ht with
        | node _  _ hl hr hiff =>
          · rw [mirror]
            apply IsFull.node
            exact ih_r hr
            · apply ih_l hl
            · simp [mirror_Eq_nil_Iff, *]
```

The key here is the case distinction on the hypothesis ht : IsFull (Tree.node a l r). The cases tactic notices that the IsFull.nil introduction rule cannot have been used to derive ht, so it only produces one case, corresponding to IsFull. node. As usual, the tactical proof will make more sense if you inspect it in Visual Studio Code, moving the cursor around.

= 6.6.4 First-Order Terms <first-order-terms>

Our last example is based on an inductive type of first-order terms:

```txt
inductive Term (α β : Type) : Type where
  | var : β → Term α β
  | fn : α → List (Term α β) → Term α β
```

A first-order term is either a variable x or a function symbol f applied to a list of arguments: $( sans(f) ) ( t _ ( 1 ) , dots.h , t _ ( n ) ) ,$ , where the mathematical variables $t _ ( 1 ) , . . . , t _ ( n )$ stand for the arguments, which are themselves terms. Thus, sin(max(x, y)) is a first-order term. The parameters α and β are the types of function symbols and variables, respectively.

Not all terms are legal. For example, the term min(cos(a), cos(a, b)) is considered ill-formed, because the function cos is invoked with inconsistent number of arguments (1 versus 2). Along with α and β, we also consider the arity, represented by a function arity : α → N indicating how many arguments each function symbol takes. For example, a binary symbol has arity 2.

The WellFormed predicate then checks whether the given term only contains function symbol applications with the specified number of arguments:

```ocaml
inductive WellFormed {α β : Type} (arity : α → N) :
  Term α β → Prop where
  | var (x : β) : WellFormed arity (Term.var x)
  | fn (f : α) (ts : List (Term α β))
      (hargs : ∀t ∈ ts, WellFormed arity t)
      (hlen : length ts = arity f) :
    WellFormed arity (Term.fn f ts)
```

The var case states that variables are always well formed. The fn case checks that the arguments ts are recursively well formed and that the length of ts equals the specified arity for the function symbol f in question.

Another interesting property of first-order terms is whether they contain variables. This can be checked easily using an inductive predicate:

```txt
inductive VariableFree {α β : Type} : Term α β → Prop where
  | fn (f : α) (ts : List (Term α β))
      (hargs : ∀t ∈ ts, VariableFree t) :
    VariableFree (Term.fn f ts)
```

There is no introduction rule corresponding to Term.var because variables are never variable-free.

= 6.7 Induction Pitfalls <induction-pitfalls>

Some care is needed when invoking induction on inductive predicates. The arguments of inductive predicates often evolve through the induction. Such details are often glossed over in informal proofs, but proof assistants require us to be precise.

Recall the definition of even numbers:

```ocaml
inductive Even : N → Prop where
  | zero : Even 0
  | add_two : ∀k : N, Even k → Even (k + 2)
```

If the goal has the form h : Even n ⊢ P n, applying induction on h will produce the following subgoals:

$tack.r sans(P o)$

```txt
k : N, hk : P k ⊢ P (k + 2)
```

This works as desired.

The problem is when Even’s argument is not a variable. Applying induction on the hypothesis hev in the goal hev : Even (2 \* n + 1) ⊢ False fails with an error:

index in target’s type is not a variable (consider using the ‘cases‘ tactic instead)

To solve this issue, we need to replace 2 \* n + 1 by a variable m and add an equation m = 2 \* n + 1 as a hypothesis:

```txt
m : 2 * n + 1, hev : Even m ⊢ False
```

This goal is logically equivalent, but now induction produces two subgoals:

```javascript
                                    m n : N, hm : 0 = 2 * n + 1 ⊢ False
m : 2 * n + 1, ih : m = 2 * n + 1 → False, hm : m + 2 = 2 * n + 1 ⊢ False
```

Sadly, the second subgoal is not provable. The problem is that we want to instantiate the n in the induction hypothesis ih with n - 1 but n is not instantiable.

The solution? We need to universally quantify over n to be able to instantiate it in the induction hypothesis. This is achieved by specifying generalizing n after induction h. Now we obtain the subgoals

```javascript
                                        m n : N, hm : 0 = 2 * n + 1 ⊢ False
m : 2 * n + 1, ih : ∀n, m = 2 * n + 1 → False, hm : m + 2 = 2 * n + 1 ⊢ False
```

Now the variable n in the induction hypothesis is disconnected from the variable n in the rest of the goal, and we can instantiate the hypothesis’s n with n - 1. Putt ng all o t s toget er, we obta n Putting all of this together. we obtain

```txt
theorem Not_Even_two_mul_add_one (m n : N)
      (hm : m = 2 * n + 1) :
    ¬ Even m :=
  by
    intro h
    induction h generalizing n with
    | zero            => linarith
    | add_two k hk ih =>
      apply ih (n - 1)
      cases n with
```

```txt
linarith             invokes a procedure for linear arithmetic
```

= 6.8. Summary of Newly Introduced Lean Constructs <summary-of-newly-introduced-lean-constructs>

```txt
| zero => simp at *
| succ n’ =>
  simp at *
  linarith
```

We use the theorem Nat.succ\_eq\_add\_one to rewrite terms of the form Nat.succ n to n + 1 and the linarith tactic to perform simple arithmetic reasoning. The theorem is very useful when we face a mixture of Nat.succ and addition.

= 6.8 Summary of Newly Introduced Lean Constructs <summary-of-newly-introduced-lean-constructs-1>

= Theorems <theorems>

```matlab
funext               functional extensionality
propext             propositional extensionality
```

= Tactic <tactic>
