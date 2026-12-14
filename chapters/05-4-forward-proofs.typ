#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "4. Forward Proofs", is-chapter: true)

Tactical proofs work backwards. They start from the goal and reduce it to existing theorems and hypotheses. Often it makes sense to work in a forward fashion: to start with existing theorems and hypotheses and proceed step by step towards our goal. Structured proofs are a style that supports this kind of reasoning. Tactical proofs tend to be easier to write but harder to read. Most users combine the two styles, using whichever seems the most appropriate for the situation. The higher readability of structured proofs make them popular with some users.

Structured proofs are syntactic sugar sprinkled over Lean’s proof terms. They are built using keywords such as assume, have, let, and show that mimic penand-paper proofs. All Lean proofs, whether tactical or structured, are reduced internally to proof terms. We have seen some specimens already, in Chapter 3: Given hypotheses ha : a and hab : a → b, the term hab ha is a proof term for the proposition b, and we write hab ha : b. The names of theorems and hypotheses, such as ha and hab, are also proof terms. Pushing this idea further, given hbc : b → c, we can build the proof term hbc (hab ha) for the proposition c. We can think of hab as a function that converts a proof of a to a proof of b, and similarly for hbc.

Structured proofs are the default in Lean. They can be used outside tactic mode. To enter tactic mode, we must use the by command.

The concepts covered here are described in more detail in Chapters 2 to 4 of Theorem Proving in Lean 4 \[13\]. Nederpelt and Geuvers’s textbook \[22\] is another useful reference.

= 4.1 Structured Proofs <structured-proofs>

As a first example, consider the following structured proof:

```txt
theorem fst_of_two_props :
    ∀a b : Prop, a → b → a :=
  fix a b : Prop
  assume ha : a
  assume hb : b
  show a from
    ha
```

Each variable bound by a ∀ quantifier and each assumption of an implication is introduced explicitly in the proof using the fix and assume commands. Several variables can be introduced simultaneously. We will often omit the types of variables, especially when they can be guessed from their names; however, we will always spell out the propositions and put them one per line, to increase readability— which is, after all, one of the main potential advantages of the structured style. The show . . . from command at the end repeats the proposition to prove, for the sake of readability, and gives the proof after the keyword from. The goal at this point is a b : Prop, ha : a, hb : b ⊢ a.

Informally, we could write the proof as follows:

Fix some propositions a and b.

Assume (ha) a and (hb) b are true.

We must show a. This follows trivially from ha.

Some authors would insert qualifiers such as “arbitrary but fixed” in front of “propositions,” or they would write “Let a and b be some propositions.” All these variants are equivalent. And instead of “⊓⊔,” we could write “QED” to conclude the proof.

The Lean proof above is atypical in that the goal’s target appears among the hypotheses. Usually, we must perform some intermediate reasoning steps, essentially of the form “from so-and-so, we have such-and-such.” In Lean, each intermediate step takes the form of a have command, as in the following example:

```txt
theorem prop_comp (a b c : Prop) (hab : a → b) (hbc : b → c) :
    a → c :=
  assume ha : a
  have hb : b :=
    hab ha
  have hc : c :=
    hbc hb
  show c from
    hc
```

Informally:

```txt
Assume (ha) a is true.
From ha and hab, we have (hb) b.
From hb and hbc, we have (hc) c.
We must show c. This follows trivially from hc.
```

Notice that this is a forward proof: It progresses one theorem at a time from the hypothesis a to the desired theorem c. Modus ponens (“from a and a → b, derive b”) is expressed by simple juxtaposition (e.g., hab ha).

In general, the fix–assume–show skeleton repeats the theorem’s statement. We often name the fixed variables after the bound variables from the goal, as we did here, but this is not mandatory. Moreover, it is good practice to avoid shadowing existing variables. Between the last fix or assume and the show, we can have as many have commands as we want, depending on how detailed we want the argument to be. Details can increase readability, but providing too many can overwhelm the reader.

The have command has a similar syntax to theorem but appears inside a structured proof. We can also think of a have as a definition. In have hb : b := hab ha, the right-hand side hab ha is a proof term for b, and the left-hand side hb is defined as a synonym for that proof term. From then on, hb and hab ha can be used interchangeably. Since hb and hc are used only once and their proofs are very short, experts would tend to inline them, replacing hc by hbc hb and then hb by hab ha, yielding

```txt
theorem prop_comp_inline (a b c : Prop) (hab : a → b)
    (hbc : b → c) :
  a → c :=
  assume ha : a
  show c from
    hbc (hab ha)
```

A typical structured proof has the following fix–assume–have–show format:

```verilog
theorem hr :
    ∀(c1 : σ1) . . . (cl : σl), P1 → · · · → Pm → R :=
  fix (c1 : σ1) . . . (cl : σl)
  assume h1 : P1

  assume hm : Pm
  have k1 : Q1 := . . .

  have kn : Qn := . . .
  show R from . . .
```

= 4.2 Structured Constructs <structured-constructs>

The previous section presented the main commands for writing structured proofs: fix, assume, have, and show. We now review the components of structured proofs more systematically.

= Theorem or Hypothesis <theorem-or-hypothesis>

The simplest structured proof, apart from sorry, is the name of a theorem or hypothesis. If we have

```python
theorem two_add_two_Eq_four :
    2 + 2 = 4 :=
  by . . .
```

then the theorem name two\_add\_two\_Eq\_four can be used as a proof of 2 + 2 = 4 later. For example:

```python
theorem this_time_with_feeling :
    2 + 2 = 4 :=
  two_add_two_Eq_four
```

We can pass arguments to theorems to instantiate ∀ quantifiers and to discharge assumptions. Suppose the theorem add\_comm (m n : N) : add m n = add n m is available, and suppose we want to prove its instance add 0 n = add n 0. This can be achieved neatly using the name of the theorem and two arguments:

```txt
theorem add_comm_zero_left (n : N) :
    add 0 n = add n 0 :=
  add_comm 0 n
```

This is equivalent to the tactical proof by exact add\_comm 0 n but is more concise. The exact tactic can be seen as the inverse of by. Why enter tactic mode only to leave it immediately?

As with exact and apply, the theorem or hypothesis’s statement is matched with the current goal up to computation. This gives some flexibility.

= fix <fix>

```txt
fix names : type
```

The fix command moves ∀-quantified variables from the goal’s target to the local context. It is a structured version of the intro tactic.

Note that the standard Lean tactic for fixing variables is fun. We prefer to use fix, which is provided by LoVelib, as a more readable alternative. We will keep fun for specifying anonymous functions.

= assume <assume>

assume name : proposition

The assume command moves the leading assumption from goal’s target to the local context. It can be seen as a structured version of the intro tactic.

Note that the standard Lean tactic for stating assumptions is fun. We prefer to use assume, which is provided by LoVelib, as a more readable alternative. We will keep fun for specifying anonymous functions.

= have <have>

```txt
have name : proposition :=
  proof
```

The have command lets us state and prove an intermediate theorem, which may refer to names introduced by previous fixes, assumes, and haves. The proof can be tactical or structured. Generally, we tend to use structured proofs to sketch the main argument and resort to tactical proofs for proving subgoals or uninteresting intermediate steps. Another kind of mixture arises when we pass arguments to theorem names. For example, given hab : a → b and ha : a, the tactic exact hab ha will prove the goal ⊢ b. Here, hab ha is a proof term nested inside a tactic.

= let <let>

$( l e t ) ~ n a m e ~ [ : t y p e ] ~ : = t e r m$

The let command introduces a new local definition. It can be used to name a complex object that occurs several times in the proof afterwards. It is similar to have but is designed for computable data, not proofs. Expanding or introducing a let corresponds to ζ-conversion (Section 3.2).

The construct let name \[: type\] := term must be followed by a line break or a semicolon (;).

= show <show>

```txt
show proposition from
  proof
```

The show command lets us repeat the goal to prove, which can be useful as documentation. It also allows us to rephrase the goal in a syntactically equal form up to computation. Instead of the syntax show proposition from proof, we can simply write proof if we do not want to repeat the goal and do not need to rephrase it. The proof can be tactical or structured.

= 4.3 Forward Reasoning about Connectives and Quantifiers <forward-reasoning-about-connectives-and-quantifiers>

Reasoning about the logical connectives and quantifiers in a forward fashion uses the same introduction and elimination rules as in tactic mode (Section 3.3). A few examples will give the flavor. Let us start with conjunction:

```txt
theorem And_swap (a b : Prop) :
    a ∧ b → b ∧ a :=
  assume hab : a ∧ b
  have ha : a :=
    And.left hab
  have hb : b :=
    And.right hab
  show b ∧ a from
    And.intro hb ha
```

Even readers who do not know what And.left etc. mean can understand that we extract a and b from a ∧ b and put them back together as b ∧ a. Mathematicians would probably have an easier time making sense of this proof than of its tactical counterpart:

```txt
theorem And_swap_tactical (a b : Prop) :
    a ∧ b → b ∧ a :=
  by
    intro hab
    apply And.intro
    apply And.right
    exact hab
    apply And.left
    exact hab
```

In general, backward proofs are easier to derive “mindlessly,” and most of the automation provided by proof assistants works backwards. This makes sense: Pre-tend that you are Miss Marple or Hercule Poirot on a murder investigation. A backward investigation would start from the crime scene and try to extract clues that potentially connect a handful of suspects to the crime. In contrast, a forward investigation might start by questioning as many as eight billion people to determine whether they have an alibi. Which approach is more likely to succeed?

Our next examples concern one-point rules. These are theorems that can be used to eliminate a quantifier when the bound variable can effectively take only one value. For example, the proposition ∀n, n = 666 → beast ≥ n can be simplified to beast ≥ 666. The following theorem justifies this simplification:

```txt
theorem Forall.one_point {α : Type} (t : α) (P : α → Prop) :
    (∀x, x = t → P x) ↔ P t :=
  Iff.intro
    (assume hall : ∀x, x = t → P x
     show P t from
       by
        apply hall t
        rfl)
    (assume hp : P t
     fix x : α
     assume heq : x = t
     show P x from
      by
        rw [heq]
         exact hp)
```

The proof may look intimidating, but it was not hard to develop. The key was to proceed one step at a time. At first, we observed that the goal is an equivalence, so we wrote

```txt
Iff.intro (_) (_)
```

where Iff.intro is the introduction rule for ↔ (Section 3.3). The two placeholders are important to make this proof well formed. We use parentheses because we strongly suspect that the subproofs will be nontrivial. Because proofs are basically terms, which are basically programs, the advice we gave in Section 1.4 applies here as well, mutatis mutandis:

The key idea is that the proof should be syntactically correct at all times. The only red underlining we should see in Visual Studio Code should appear under the placeholders. In general, a good principle for proof development is to start with a proof that compiles, perform the smallest change possible to obtain a new compiling proof, and repeat until the proof is complete.

Hovering over the first placeholder makes the corresponding subgoal appear. We can see that Lean expects a proof of ⊢ (∀x, x = t → P x) → P t, so we provide a suitable skeleton. A structured proof of an implication consists of an assume followed by a show:

```txt
Iff.intro
  (assume hall : ∀x, x = t → P x
   show P t from
     _)
  (_)
```

Each of the remaining placeholders can be replaced by a structured proof or a tactical proof. To eliminate the first placeholder, we enter tactic mode and apply the instance t = t → P t of the assumption ∀x, x = t → P x to the goal ⊢ P t. This leaves the proof obligation t = t, which we dischage using the rfl tactic:

```txt
Iff.intro
  (assume hall : ∀x, x = t → P x
   show P t from
     by
       apply hall t
       rfl))
  (_)
```

The second placeholder stands for ⊢ P t → ∀x, x = t → P x. To eliminate it, we write assume corresponding to the first implication’s assumption, fix for ∀, assume for the second implication’s assumption, and show for the conclusion:

```txt
(assume hp : P t
 fix x : α
 assume heq : x = t
 show P x from
   _)
```

The show’s proof is tactical: We rewrite x to t in ⊢ P x, obtaining ⊢ P t, which matches the assumption hp:

```txt
(assume hp : P t
 fix x : α
 assume heq : x = t
 show P x from
   by
     rw [heq]
     exact hp)
```

Let us check that the one-point rule actually works on our motivating example:

```txt
theorem beast_666 (beast : N) :
    (∀n, n = 666 → beast ≥ n) ↔ beast ≥ 666 :=
  Forall.one_point _ _
```

It works. Instead of Forall.one\_point \_ \_, we could also have written Forall. one\_point 666 (fun m → beast ≥ m).

Finally, the one-point rule for ∃ demonstrates how to use the introduction and elimination rules for ∃ in a structured proof:

```txt
theorem Exists.one_point {α : Type} (t : α) (P : α → Prop) :
    (∃x : α, x = t ∧ P x) ↔ P t :=
  Iff.intro
    (assume hex : ∃x, x = t ∧ P x
     show P t from
       Exists.elim hex
         (fix x : α
          assume hand : x = t ∧ P x
          have hxt : x = t :=
```

```txt
        And.left hand
      have hpx : P x :=
        And.right hand
      show P t from
        by
         rw [←hxt]
         exact hpx))
(assume hp : P t
 show ∃x : α, x = t ∧ P x from
   Exists.intro t
     (have tt : t = t :=
       by rfl
      show t = t ∧ P t from
        And.intro tt hp))
```

Although the proof might look overwhelming, it was developed mostly without thinking using the same procedure as for the proof of the one-point rule for ∀. First, we use the introduction rule for ↔:

For the first placeholder, we must provide a proof of P t under the assumption ∃x : α, x = t ∧ P x. Thus, we expand the proof skeleton to

```txt
Iff.intro
  (assume hex : ∃x : α, x = t ∧ P x
   show P t from
     _)
  (_)
```

At this point, we want to extract the witness for x in the assumption hex. To achieve this, we use the elimination rule for ∃:

```txt
Iff.intro
  (assume hex : ∃x : α, x = t ∧ P x
   show P t from
     Exists.elim hex (_))
  (_)
```

The first placeholder asks for a proof of the subgoal ⊢ ∀x, x = t ∧ P x → P t. We sketch one:

```txt
Iff.intro
  (assume hex : ∃x : α, x = t ∧ P x
   show P t from
     Exists.elim hex
       (fix x : α
        assume hand : x = t ∧ P x
        show P t from
         _))
  (_)
```

Notice how the subproof mirrors the subgoal, with fix corresponding to ∀, assume corresponding to →’s assumption, and show corresponding to →’s conclusion. We can now access the witness x and its characteristic property x = t ∧ P x.

= 4.3. Forward Reasoning about Connectives and Quantifiers <forward-reasoning-about-connectives-and-quantifiers-1>

Next, we extract the two conjuncts of x = t ∧ P x, using the have command and the elimination rules for ∧ (And.left and And.right):

```txt
Iff.intro
  (assume hex : ∃x : α, x = t ∧ P x
   show P t from
     Exists.elim hex
       (fix x : α
        assume hand : x = t ∧ P x
        have hxt : x = t :=
          And.left hand
        have hpx : P x :=
          And.right hand
        show P t from
          _))
  (_)
```

Now we can attempt a proof of P t. We rewrite t into x and apply the hypothesis P x:

```txt
Iff.intro
  (assume hex : ∃x : α, x = t ∧ P x
   show P t from
     Exists.elim hex
       (fix x : α
        assume hand : x = t ∧ P x
        have hxt : x = t :=
          And.left hand
        have hpx : P x :=
          And.right hand
        show P t from
          by
            rw [←hxt]
            exact hpx))
  ()
```

For the remaining placeholder, we first provide a proof skeleton based on the subgoal ⊢ P t → ∃x : α, x = t ∧ P x:

```txt
(assume hp : P t
 show ∃x : α, x = t ∧ P x from
  _)
```

Then we use the introduction rule for ∃ to provide the witness t:

```txt
(assume hp : P t
 show ∃x : α, x = t ∧ P x from
   Exists.intro t (_))
```

Then comes more boilerplate:

```txt
(assume hp : P t
 show ∃x : α, x = t ∧ P x from
   Exists.intro t
```

```txt
(show t = t ∧ P t from
  _))
```

The last conjunction, t = t ∧ P t, is easy to prove: Its left-hand side follows by reflexivity, and its right-hand side is simply the assumption hp. Finally, we get

```txt
(assume hp : P t
 show ∃x : α, x = t ∧ P x from
   Exists.intro t
     (have tt : t = t :=
        by rfl
      show t = t ∧ P t from
        And.intro tt hp))
```

To develop the above structured proofs, we used largely the same procedure as for exhibiting an inhabitant of a type (Section 1.4), understanding the function arrow as implication. The similarity between the two procedures is no coincidence, as we will see in Section 4.7.

= 4.4 Calculational Proofs <calculational-proofs>

In informal mathematics, we often express proofs as transitive chains of equalities, inequalities, or equivalences (e.g., a = b = c, a ≥ b ≥ c, or a ↔ b ↔ c). In Lean, such calculational proofs are supported by the calc command, which provides a lightweight syntax and takes care of applying transitivity theorems for preregistered relations, such as equality and the arithmetic comparison operators.

The general syntax is as follows:

```verilog
calc
  term0 op1 term1 :=
    proof1
    op2 term2 :=
    proof2

  _ opn termn :=
    proofn
```

The underscores (\_) are part of the syntax. Each proofi justifies the statement termi-1 opi termi. The operators $o p _ ( i )$ need not be identical, but they must be compatible with each other. For example, =, \<, and ≤ are compatible, whereas \> and \< are not.

A simple example follows:

```txt
theorem two_mul_example (m n : N) :
    2 * m + n = m + n + m :=
  calc
    2 * m + n = m + m + n :=
      by rw [Nat.two_mul]
      = m + n + m :=
      by ac_rfl
```

Mathematicians (assuming they would condescend to offer a justification for such a trivial result) could have written the above proof roughly as follows:

```txt
2 * m + n = (m + m) + n
         = m + n + m
```

```txt
                       (since 2 * m = m + m)
(by associativity and commutativity of +)
                                         ⊓⊔
```

In the Lean proof, the underscore stands for the term (m + m) + n, which we would have had to repeat had we written the proof without calc:

```txt
theorem two_mul_example_have (m n : N) :
    2 * m + n = m + n + m :=
  have hmul : 2 * m + n = m + m + n :=
    by rw [Nat.two_mul]
  have hcomm : m + m + n = m + n + m :=
    by ac_rfl
  show _ from
    Eq.trans hmul hcomm
```

Notice that with haves, we also need to explicitly invoke Eq.trans and to give names to the two intermediate steps.

= 4.5 Forward Reasoning with Tactics <forward-reasoning-with-tactics>

Many users prefer the tactic mode to structured proofs. But even in tactic mode, it can be useful to reason in a forward fashion, mixing forward and backward reasoning steps. The structured proof commands have, let, and calc are also available as tactics, making this possible.

The following example demonstrates the have and let tactics on a theorem we have seen several times already:

```ocaml
theorem prop_comp_tactical (a b c : Prop) (hab : a → b)
    (hbc : b → c) :
    a → c :=
  by
    intro ha
    have hb : b :=
      hab ha
    let c’ := c
    have hc : c’ :=
      hbc hb
    exact hc
```

= have <have-1>

```txt
have name : proposition :=
  proof
```

The have tactic lets us state and prove an intermediate theorem in tactic mode. Afterwards, the theorem is available as a hypothesis in the goal state.

*let*


$ ( l e t ) ~ n a m e ~ [ : t y p e ] ~ : = t e r m $


The let tactic lets us introduce a local definition in tactic mode. Afterwards, the defined symbol and its definition are available in the goal state.

*calc*

```txt
calc
  term0 op1 term1 :=
    proof1
   op2 term2 :=
    proof2

   _ opn termn :=
    proofn
```

The calc tactic lets us enter a calculational proof (Section $4 . 4$ in tactic mode. The tactic has the same syntax as the structured proof command of the same name. We can regard calc . . . , where calc is a tactic, as an alias for apply (exact calc $dots.c$ , where calc is the structured proof command described above.

= 4.6 Dependent Types <dependent-types>

Dependent types are the defining feature of the dependent type theory family of logics. Although you may not be familiar with the terminology, you are likely to be familiar with the concept in some form or other.

Consider a function pick that takes a natural number n (i.e., a value from N $\{ 0 , 1 , 2 , dots.h \}$ and that returns a natural number between 0 and n. Intuitively, pick n should have the type $\{ 0 , 1 , dots.h , n \} ( i . e . )$ , the type consisting of all natural numbers $bold(i) <= sans(n)$ . In Lean, this type is written $\{ upright(i) : NN "//" upright(i) <= sans(n) \}$ . This would be the type of pick n. Mathematically inclined readers might want to think of pick as an N-indexed family of terms


$ upright(( p i c k n : ( i : N "//" i <= n ) ) _ ( n : N )) $


in which the type of each term depends on the index—e.g., pick $mono(5) : \{ mono(i) : NN m a t h b i n ( "//" )$ $bold(i) <= 5 \}$ . But what would be the type of pick itself? We would like to express that pick is a function that takes an argument n : N and that returns a value of type $\{ upright(i) : NN "//" upright(i) <= sans(n) \}$ . To capture this, we will write


$ mono(p i c k : ( n : N ) -> ( i : N m a t h b i n ( "//" ) i <= n ) ) $


This is a dependent type: The type of the result depends on the value of the argument n. (The variable name n itself is immaterial; we could also write m $sans(o r) sans(x) .$

Unless otherwise specified, a dependent type means a type depending on a (non-type) term, as above, with n : N as the term and $\{ upright(i) : upright(N) "//" upright(i) <= sans(n) \}$ as the type that depends on it. But:

A type may also depend on another type—for example, the type constructor List, its η-expanded variant fun $( frak( ( alpha ) ) ) c o l o n sans(T y p e) |-> sans(L i s t)( frak( ( alpha ) ) ) _ ( p m b ( r ) )$ or the polymorphic type fun $alpha : ( sans(T y p e) ) |-> alpha -> alpha$ of functions with the same domain and codomain.

A term may depend on a type—for example, the polymorphic identity function fun $alpha : sans(T y p e) |-> sans(f u n) sans(x) : alpha |-> sans(x) .$

And of course, a term may also depend on a term—for example, fun $sans(n) : NN$ $|-> n + 2 ,$

In summary, there are four cases for fun $sans(x) |-> sans(t) sans(:)$

#table(
  columns: 3,
  [Body (t)], [Argument (x)], [Description], [A term], [depending on a term], [Simply typed λ-expression], [A type], [depending on a term], [Dependent type (in the narrow sense)], [A term], [depending on a type], [Polymorphic term], [A type], [depending on a type], [Polymorphic type constructor]
)

The last three rows correspond to the three axes of Henk Barendregt’s λ-cube.1

The App and Fun rules presented in Section 1.3 must be generalized to work with dependent types:


$ frac(sans(C l) sans(t) : ( sans(x) : sigma ) -> tau [ sans(x) ] quad sans(C l) sans(u) : sigma, sans(C l) tack.r sans(t u) : tau [ sans(u) ]) sans(A p p) ^ ( ' ) \ ( frac(sans(C) "," sans(x) : sigma tack.r sans(t) : tau [ sans(x) ], sans(C l) tack.r ( sans(f u n) sans(x) : sigma |-> sans(t) ) : ( sans(x) : sigma ) -> tau [ sans(x) ]) sans(F u n) ^ ( ' ) ) $


The notation τ\[x\] stands for a type that may contain $sans(X) _ ( r )$ and τ\[u\] stands for the same type where all occurrences of x have been replaced by u.

The simply typed case arises when x does not occur in τ\[x\]. Then, we can simply write σ → instead of $( sans(x) : sigma ) ->$ . The familiar notation $sigma -> tau$ is equivalent to $( \_ : sigma ) -> tau .$ It is easy to check that $sans(A P P ^ ( ' ))$ and $sans(F U N ^ ( ' ))$ coincide with App and Fun when x does not occur in τ\[x\].

The example below demonstrates App′:


$ frac(tack.r sans(p i c k) : ( sans(n) : NN ) -> ( mono(i) : NN m a t h b i n ( "//" ) mono(i) <= sans(n) ) wide tack.r sans(delta) : NN, tack.r sans(p i c k) sans(delta) : ( mono(i) : NN m a t h b i n ( "//" ) mono(i) <= sans(delta) ) ) sans(A P P) ^ ( ' ) $


The next example demonstrates $sans(F U N ^ ( ' )) ;$


$ frac(( alpha : sans(T y p e) "," sans(x) : alpha tack.r sans(x) : alpha ) \ ( alpha : sans(T y p e) tack.r ( sans(f u n) sans(x) : alpha |-> sans(x) ) : alpha -> alpha ) \ sans(F u n) sans(o r) sans(F u n) ^ ( ' ), tack.r ( sans(f u n) alpha : sans(T y p e) |-> sans(f u n) sans(x) : alpha |-> sans(x) ) : ( alpha : sans(T y p e) ) -> alpha -> alpha) sans(F u n) ^ ( ' ) $


The picture is incomplete because we only check that the terms—the entities on the left-hand side of a colon (:)—are well typed. The types—the entities on the right-hand side of a colon—should also be checked, using the same type system. For example, the type of Nat.succ is N → N, whose type is Type. Types of types, such as Type and Prop, are called universes. We will study them more closely in Chapter 12.

1#link("https://en.wikipedia.org/wiki/Lambda_cube")[https:\/\/en.wikipedia.org\/wiki\/Lambda\_cube]

Remarkably, universal quantification is simply an alias for a dependent type: ∀x : σ, τ abbreviates (x : σ) → τ. This will become clearer below.

= 4.7 The PAT Principle <the-pat-principle>

You will likely have noticed that the same symbol → is used both for implication (e.g., False → True) and as the type constructor of functions (e.g., Z → N). Without context, we cannot tell whether a → b refers to the type of a function with domain a and codomain b or to the proposition “a implies b.”

It turns out that the two concepts not only look the same, they are the same. This is called the PAT principle, where PAT is a double mnemonic:


$ sans(P A T) = sans(p r o p o s i t i o n s) sans(a s) sans(t y p e s) $



$ sans(P A T) = sans(p r o o f s a s t e r m s) $


Furthermore, because types are also terms, it also means that propositions are terms. However, PAT is not a quadruple mnemonic ( #strike[PAT = proofs as types] ). Also note that not all types are propositions, and not all terms are proofs.

By using terms and types to represent proofs and propositions, dependent type theory achieves a considerable economy of concepts. The question

= “Is H a proof of P?” <is-h-a-proof-of-p>

becomes equivalent to

= “Does the term H have type P?” <does-the-term-h-have-type-p>

As a result, inside of Lean, there is no proof checker, only a type checker. Proofs are checked by the type checker.

Let us review the dramatis personae one by one. We use the mathematical variables σ, τ for types; P, Q for propositions; t, u, x for terms; and h, G, H, for proofs.

Starting with “propositions as types,” for types, we have the following:

σ → τ is the type of functions from σ to τ.

(x : σ) → τ\[x\] is the dependent type of functions from x : σ to τ\[x\].

In contrast, for propositions, we have the following:

P → Q can be read as “P implies Q,” or as the type of functions mapping proofs of P to proofs of Q.

∀x : σ, Q\[x\] can be read as “for all x, Q\[x\],” or as the type of functions of type (x : σ) → Q\[x\], mapping values x of type σ to proofs of Q\[x\].

Continuing with “proofs as terms,” for terms, we have the following:

A constant is a term.

A variable is a term.

t u is the application of function t to argument u.

fun x → t\[x\] is a function mapping x to t\[x\].

In contrast, for proofs (i.e., proof terms), we have the following:

The name of a theorem or hypothesis is a proof.

H t, which instantiates the leading ∀ quantifier of proof H’s statement with term t, is a proof.

H G, which discharges the leading assumption of H’s statement with proof G, is a proof. This operation is called modus ponens.

fun h : P → H\[h\] is a proof of P → Q, assuming H\[h\] is a proof of Q for all h : P.

fun x : σ → H\[x\] is a proof of ∀x : σ, Q\[x\], assuming H\[x\] is a proof of Q\[x\] for all x : σ.

The last two cases are justified by the Fun′rule. In a structured proof, as opposed to a raw proof term, we would write assume or fix instead of fun, and we would probably want to repeat the conclusion using show for readability, as follows:

```txt
theorem case_4 :
    P → Q :=
  assume h : P
  show Q from
    H[h]
```

```txt
theorem case_5 :
    ∀x : σ, Q[x] :=
  fix x : σ
  show Q[x] from
    H[x]
```

The terminology of dependent type theory can be quite confusing, because some words have a narrow and a broad sense. The following diagram captures the various meanings of important words:

#image("/images/inline-002.jpg", alt: "")

In the broad sense, any expression is a term, any expression that may occur on the right-hand side of a typing judgment is a type, and any expression that may occur on the right-hand side of a typing judgment with a type on its left-hand side is a universe. This is consistent with the reading of t : u as “t has type u” and the notion that universes are types of types.

Some Lean commands have two names but are essentially the same by the PAT principle. This is the case for fix and assume; indeed, both are LoVelib aliases for fun. There are also pairs with slightly different behavior, such as def\/theorem and let\/have. The fundamental difference is this: When we define some function or data, we care not only about the type but also about the body—the behavior. On the other hand, once we have proved a theorem, the proof itself becomes irrelevant. All that matters is that there is a proof. We will return to the topic of proof irrelevance in Chapter 12.

The following table summarizes the differences between tactical proofs, structured proofs, and raw proof terms:

#table(
  columns: 3,
  [Tactical proof], [Structured proof], [Raw proof term], [intro x], [fix x : τ], [fun x 7→], [intro h], [assume h : P], [fun h 7→], [have k := H], [have k := H], [(fun k 7→ ...) H], [let x := t], [let x := t], [(fun x 7→ ...) t], [exact (H : P)], [show P from H], [H : P], [calc], [calc], [calc]
)

Notice that let x : = t followed by u is essentially a way of writing (fun x → u) t, except that β-reduction is disabled.

= 4.8 Induction by Pattern Matching and Recursion <induction-by-pattern-matching-and-recursion>

In Section 3.6, we reviewed the use of the induction tactic to perform proofs by induction. An alternative, more flexible style relies on pattern matching and the PAT principle.

Recall the definition of the reverse of a list from the end of Section 2.2.3:

```txt
def reverse {α : Type} : List α → List α
  | []  => []
  | x :: xs => reverse xs ++ [x]
```

In fact, reverse exists as List.reverse in Lean’s standard library, with a more efficient but less convenient definition for reasoning. A useful property to prove is that reverse is its own inverse: reverse (reverse xs) = xs for all lists xs. However, if we try to prove it by induction, we quickly run into an obstacle. The induction step is

```txt
ih : ∀xs, reverse (reverse xs) = xs ⊢ reverse (reverse xs ++ [x]) = x :: xs
```

Notice the unpleasant presence of ++ \[x\] inside the double reverse sandwich. We need a way to “distribute” the outer reverse over ++ to obtain a term that matches the induction hypothesis’s left-hand side. The trick is to prove and use the following theorem:

```txt
theorem reverse_append {α : Type} :
    ∀xs ys : List α,
      reverse (xs ++ ys) = reverse ys ++ reverse xs
  | [],     ys => by simp [reverse]
  | x :: xs, ys => by simp [reverse, reverse_append xs]
```

The theorem’s proof arguably looks more like a recursive function definition than a proof. The patterns on the left, \[\] and x :: xs, correspond to the two constructors of the ∀-quantified variable xs. On the right-hand side of each =\> symbol is a proof for the corresponding case. The variables on which we can pattern-match are those that appear in the ∀ quantifiers, in order of occurrence (here, xs and ys). Inside the induction step’s proof, the induction hypothesis is available under the same name as the theorem we are proving (reverse\_append).

We explicitly pass xs as an argument to the induction hypothesis. This restricts the hypothesis so that it only applies to xs but not to other lists. In particular, this ensures that the theorem will not be applied to x :: xs, which could lead to a circular proof: “To prove reverse\_append (x :: xs), use reverse\_append (x :: xs).” Lean’s termination checker would notice that the proof is ill-founded and raise an error, but we want to avoid that. In addition, the explicit argument xs is useful as documentation, effectively saying, “The only recursive instance of the theorem we need is the one on xs.”

For reference, a tactical proof would be as follows:

```txt
theorem reverse_append_tactical {α : Type} (xs ys : List α) :
    reverse (xs ++ ys) = reverse ys ++ reverse xs :=
  by
    induction xs with
    | nil          => simp [reverse]
    | cons x xs’ ih => simp [reverse, ih]
```

The theorem would also be provable, and useful, if we put \[y\] instead of ys. But it is a good habit to state theorems as generally as possible. This results in more reusable libraries. Moreover, this is often necessary to obtain a strong enough induction hypothesis in a proof by induction. In general, finding the right inductions and theorems can require thought and creativity.

Simultaneous pattern matching on multiple variables is supported (e.g., xs and ys above). The patterns are then separated by commas. The general format is

```txt
theorem name (params1 : type1) . . . (paramsm : typem) :
    statement
  | patterns1 => proof1

  | patternsn => proofn
```

Notice the strong similarity with the syntax of def (Section 2.2). The two commands are, in fact, almost the same, but theorem considers the defined term or the proof opaque, whereas def keeps it transparent. Since the actual proofs are irrelevant once a theorem is proved (Section 12), there is no need to expand them later. A similar distinction exists between let and have.

By the PAT principle, a proof by induction by pattern matching and recursion is the same as a recursive proof term. When we invoke the induction hypothesis, we are really just invoking a recursive function recursively. This explains why the induction hypothesis has the same name as the theorem we prove. Lean’s termination checker is used to establish well-foundedness of the proof by induction.

With the reverse\_append theorem in place, we can return to our initial goal:

```txt
theorem reverse_reverse {α : Type} :
    ∀xs : List α, reverse (reverse xs) = xs
  | [] => by rfl
  | x :: xs =>
    by simp [reverse, reverse_append, reverse_reverse xs]
```

Induction by pattern matching and recursion is popular among Lean users. Its main advantages are its convenient syntax and its support for well-founded induction, which is more powerful than structural induction as provided by the induction tactic (Section 3.7). However, in this guide, we will not need the full power of well-founded induction. Furthermore, for subtle logical reasons, induction by pattern matching and recursion is not available for inductive predicates, which are the topic of Chapter 6. For these reasons, we will often prefer the induction tactic.

= 4.9 Summary of Newly Introduced Lean Constructs <summary-of-newly-introduced-lean-constructs>

= Proof Commands <proof-commands>

#table(
  columns: 2,
  [assume], [states assumptions], [calc], [combines proofs by transitivity], [fix], [fixes variables], [have], [states an intermediate theorem], [let], [introduces a local definition], [show], [states the target]
)

= Tactics <tactics>

#table(
  columns: 2,
  [calc], [combines proofs by transitivity], [have], [states an intermediate theorem], [let], [introduces a local definition]
)

*Part II*

*Functional–Logic Programming*
