#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "3. Backward Proofs", is-chapter: true)

A tactic is a procedure that operates on the goal—the proposition to prove—and either fully proves it or produces new subgoals, or fails. When we state a theorem, the theorem statement is the initial goal. A proof is complete once all (sub)goals have been eliminated using suitable tactics. Most of the tactics described here are documented in more detail in Chapter 5 of Theorem Proving in Lean 4 \[13\].

Tactics are a backward proof mechanism. They start from the goal and work backwards towards the already proved theorems. Consider the theorems $sans(a) , sans(a) -> sans(b)$ and b → c as well as the goal ⊢ c. (Goals, like typing judgments, are identified by the symbol ⊢ .) An informal backward proof is as follows:

To prove c, by b → c it suffices to prove b.

To prove b, by a → b it suffices to prove a.

To prove a, we use a.

⊓⊔

The telltale sign of a backward proof is the phrase “it suffices to.” Notice how we progress from one goal to another $( tack.r sans(c) , tack.r sans(b) , tack.r sans(a) )$ until no goal is left to prove. By contrast, a forward proof would start from the theorem a and progress, one theorem at a time, towards the desired theorem c:

From a and a → b, we have b.

From b and b → c, we have c, as desired.

⊓⊔

A forward proof only manipulates theorems, not goals. We will study forward proofs more deeply in Chapter 4.

Informal proofs are sometimes written in a mixture of both styles. This is manageable as long as the backward steps are clearly identified, by such wording as “to prove . . . , it suffices to prove . . . .” It may help to put the ⊢ sign in front of goals as a reminder that these claims have not been proved yet.

Another format for expressing proofs you may be familiar with is natural deduction. A natural deduction derivation corresponding to the above proof is given below:


$ frac(tack.r sans(a) -> sans(b) wide tack.r sans(a), tack.r sans(b) -> sans(c))( u n d e r b r a c e ( tack.r sans(a) -> sans(b) wide tack.r sans(a) ) _ ( tack.r sans(c) ) )( -> )( sans(E) )( -> ) sans(E) $


When read from top to bottom, the derivation corresponds to a forward proof; when read from bottom to top, it corresponds to a backward proof.

= 3.1 Tactic Mode <tactic-mode>

In Chapter 2, whenever a proof was required, we simply used a sorry placeholder. For a tactical proof, we will now write by to enter tactic mode. In this mode, we can invoke a sequence of tactics.

Tactics operate on the goal, which consists of the proposition Q that we want to prove and of a local context C. The local context consists of variable declarations of the form x : σ and hypotheses of the form h : P. We write C ⊢ Q to denote a goal, where C is a list of variables and hypotheses and Q is the goal’s target.

To make things more concrete, consider the following Lean example:

```txt
theorem fst_of_two_props :
    ∀a b : Prop, a → b → a :=
  by
    intro a b
    intro ha hb
    apply ha
```

Note that the implication arrow → is right-associative; this means that a → b → a is the same as a → (b → a). Intuitively speaking, the statement has the meaning “a implies that b implies a,” or equivalently “a and b imply a.”

We will review this proof line by line. The

by

keyword indicates that we enter tactic mode, in which we can specify a proof by means of tactics. The tactics then follow, one per line and with the same indentation for all.

If we put the cursor on the by keyword, Visual Studio Code reports that the current goal is simply the original theorem statement:


$ tack.r forall sans(a) sans(b) : sans(P r o p) , sans(a) -> sans(b) -> sans(a) $


Next, the tactic

intro a b

tells Lean to fix two free variables, a and b, corresponding to the two bound variables of the same names. The tactic mimics how mathematicians work on paper: To prove a ∀-quantified proposition, it suffices to prove it for some arbitrary but fixed values of the bound variables. The goal becomes


$ sans(a) sans(b) : sans(P r o p) tack.r sans(a) -> sans(b) -> sans(a) $


where the propositions a and b are declared in the goal’s local context, on the left of the ⊢ symbol. We often use the same names for the free variables as for bound variables, as we did here, but this is not mandatory. In general, it is good practice to use unique names and avoid shadowing existing variables.

Instead of a single call to intro with two variable names, we could also have called intro twice, as intro a followed by intro b. In general, each intro invocation with n arguments extracts the next n quantified variables.

The intro tactic is not limited to quantified variables. In our proof script,

= 3.1. Tactic Mode <tactic-mode-1>

```txt
intro ha hb
```

tells Lean to move the assumptions a and b (from a → b →) to the local context and to call these hypotheses ha and hb.

Indeed, to prove an implication, it suffices to take its left-hand side as hypothesis and prove its right-hand side. Thus the goal becomes

```txt
a b : Prop, ha : a, hb : b ⊢ a
```

It is customary to prefix hypothesis names with h.

Finally, the tactic

apply ha

tells Lean to match the hypothesis a, called ha, against the goal ⊢ a. Since a is syntactically equal to a, we have a match. This completes the proof.

Informally, in a style reminiscent of pen-and-paper mathematics, we could write the proof as follows:

Let a and b be propositions.

Assume (ha) a and (hb) b are true.

To prove a, we use hypothesis ha.

(Mathematicians would probably use numeric tags such as (1) and (2) for the hypotheses instead of informative names.)

Going back to the Lean proof, we can avoid the intro invocations by declaring the variables and hypotheses as parameters of the theorem, as follows:

```txt
theorem fst_of_two_props_params (a b : Prop) (ha : a) (hb : b) :
    a :=
  by apply ha
```

The goal is

```txt
a b : Prop, ha : a, hb : b ⊢ a
```

All the parameters of the theorem are immediately available in the context. The goal is proved by apply ha, like in our previous example.

Here is an example with multiple applys in sequence:

```txt
theorem prop_comp (a b c : Prop) (hab : a → b) (hbc : b → c) :
    a → c :=
  by
    intro ha
    apply hbc
    apply hab
    apply ha
```

Putting on our mathematician’s hat, we can verbalize the last proof as follows:

Assume (ha) a is true.

To prove c, by hypothesis hbc it suffices to prove b.

To prove b, by hypothesis hab it suffices to prove a.

To prove a, we use hypothesis ha.

= 3.2 Basic Tactics <basic-tactics>

The intro and apply tactics are the staples of tactical proofs. Other basic tactics include exact, assumption, rfl, and ac\_rfl. These tactics can go a long way, if we are patient enough to carry out the reasoning using them, without appealing to stronger proof automation. They can also be used to solve various logic puzzles.

Below, the thin, large square brackets \[\] enclose optional syntax.

= intro <intro>


$ mono(i n t r o) [ n a m e _ ( 1 ) dots n a m e _ ( n ) ] $


The intro tactic moves the leading ∀-quantified variable or the leading assumption a → from the goal’s target to the local context. The tactic takes as an optional argument the name to give to the variable or to the assumption in the context, overriding the default name. If multiple names are supplied (i.e., n \> 1), multiple variables or assumptions are moved.

Given a provable goal, intro always produces a provable goal. It is therefore said to be safe.

= apply <apply>


$ mono(a p p l y) ( t h e o r e m - o r - h y p o t h e s i s ) $


The apply tactic matches the goal’s target with the conclusion of the specified theorem or hypothesis and adds the theorem or hypothesis’s assumptions as new goals. The matching is performed up to computation.

We must invoke apply with care, because it can transform a provable goal into an unprovable subgoal. For example, if the goal is ⊢ True and we apply the theorem False → True, the conclusion True is matched against the goal’s target True, and we end up with the unprovable subgoal ⊢ False. We say that apply is unsafe.

= exact <exact>


$ mono(e x a c t) quad t h e o r e m t e x t b a r o r t e x t b a r h y p o t h e s i s $


The exact tactic matches the goal’s target with the specified theorem or hypothesis, proving the goal. We can often use apply in such situations, but exact communicates our intentions better.

= assumption <assumption>

The assumption tactic finds a hypothesis from the local context that matches the goal’s target and applys it to prove the goal.

= rfl <rfl>

The rfl tactic proves goals of the form ⊢ l = r, where the two sides l and r are syntactically equal up to computation. Computation means first and foremost the expansion of definitions but also the reduction of an application of an anonymous function to an argument, and more. These conversions have traditional names. The main conversions are listed below together with examples, in a global context containing def double (n : N) : N := n + n:

```txt
α-conversion (fun x → f x) = (fun y → f y)
β-conversion (fun x → f x) a = f a
δ-conversion double 5 = 5 + 5
ζ-conversion (let n : N := 2; n + n) = 4
η-conversion (fun x → f x) = f
 ι-conversion Prod.fst (a, b) = a
```

Applying conversions repeatedly as left-to-right rewrite rules is called reduction; applying a conversion once in reverse is called expansion.

Briefly, to prove ⊢ l = r, the rfl tactic expands definitions in l and r and performs β-reduction and other reductions. It succeeds if l and r become syntactically identical at some point during this reduction process. Often, rfl succeeds where a mathematician would say “by definition.”

= ac\_rfl <ac-rfl>

The ac\_rfl is similar to rfl, but it can be used to reason up to associativity (e.g., (a + b) + c = a + (b + c) ) and commutativity (e.g, a + b = b + a). This works for binary operations that are registered as associative and commutative, such as + and \* on arithmetic types, and ∪ and ∩ on sets. We will see an example in Section 3.6.

= sorry <sorry>

The sorry proof command we encountered in Chapter 2 can be used at any point in a tactical proof, as a tactic. It “proves” the current goal without actually proving it. Use with care.

= 3.3 Reasoning about Connectives and Quantifiers <reasoning-about-connectives-and-quantifiers>

Before we learn to reason about natural numbers, lists, or other data types, we must first learn to reason about Lean’s logical connectives and quantifiers. Let us start with a simple example: commutativity of conjunction (∧).

```txt
theorem And_swap (a b : Prop) :
    a ∧ b → b ∧ a :=
  by
    intro hab
    apply And.intro
    apply And.right
    exact hab
    apply And.left
    exact hab
```

At this point, we recommend that you move the cursor over the example in Visual Studio Code, to see the sequence of proof states. By putting the cursor on or immediately after each command, you can see the effect of the command on that line. For the last line, Lean simply reports “No goals.”

The proof is a typical intro–apply–exact mixture. It uses the theorems

$( sans(A n d . i n t r o : ? a -> ? b -> ? a and ? b) ) \ ( quad sans(A n d . l e f t : ? a and ? b -> ? a) ) \ ( sans(A n d . r i g h t : ? a and ? b -> ? b) )$

where the question marks (?) indicate variables that can be instantiated—for example, by matching the goal’s target against the conclusion of a theorem. These are called metavariables.

The three theorems above are the introduction rule and the two elimination rules associated with conjunction. An introduction rule for a logical symbol (e.g., ∧) is a theorem whose conclusion has that symbol as the outermost symbol. Dually, an elimination rule has the symbol in an assumption. For each logical symbol, the introduction rules tell us how to prove a proposition with that symbol as the outermost position. By contrast, the elimination rules tell us how we must have proved such a proposition.

In the above proof, we apply the introduction rule for ∧ to prove the goal ⊢ b ∧ a, and we apply the two elimination rules to extract b and a from the hypothesis a ∧ b. It may sound strange that we “eliminate” ∧ in ⊢ b ∧ a by using a so-called introduction rule. The terminology is backward because our proofs are backward.

Question marks can also arise in goals. They indicate variables that can be instantiated arbitrarily. In the middle of the proof above, right after the tactic apply And.right, we have the goal

= $sans(a) sans(b) : sans(P r o p) m a t h b i n ( , ) sans(h a b) : sans(a) and sans(b) tack.r sans(? l e f t . a) and sans(b)$ <mathsf-a-mathsf-b-mathsf-p-r-o-p-mathbin-mathsf-h-a-b-mathsf-a-wedge-mathsf-b-vdash-mathsf-l-e-f-t-a-wedge-mathsf-b>

where ?left.a is a metavariable. The tactic exact hab matches ?left.a (in the target) with a (in hab). The procedure used to instantiate variables to make two terms syntactically equal is called unification. Matching is a special case of unification where one of the two terms contains no variables, like here.

Incidentally, whenever metavariables appear in goals, additional subgoals will also appear, with the type of each metavariable as a subgoal (e.g., ⊢ Prop). These confusing subgoals are merely a reminder that we will need to instantiate the metavariables with terms of the right type. We can usually ignore these subgoals. As soon as the metavariable is instantiated (typically when we solve another subgoal), its associated subgoal will also go away.

In Lean, unification is performed up to computation. For example, the terms (fun x → ?m) a and b can be unified by taking ?m : = b, because (fun x → b) a and b are syntactically equal up to β-conversion.

The following is an alternative proof of the theorem And\_swap:

```python
theorem And_swap_braces :
    ∀a b : Prop, a ∧ b → b ∧ a :=
  by
    intro a b hab
    apply And.intro
     exact And.right hab
```

```txt
· exact And.left hab
```

The theorem is stated differently, with a and b as ∀-quantified variables instead of parameters of the theorem. Logically, this is equivalent, but in the proof we must then introduce a and b in addition to hab.

Another difference is the use of bullets (·) in front of subproofs. When we face two or more goals to prove, it is generally good style to prefix each subproof with a period. The · tactic combinator focuses on the first subgoal; the tactics following it must prove it. In our example, the apply And.intro tactic creates two subgoals, ⊢ b and ⊢ a.

A third difference is that we now apply, by juxtaposition, And.right and And. left directly to the hypothesis a ∧ b to obtain b and a, respectively, instead of waiting for the theorems’ assumptions to emerge as new subgoals. This is a small forward step in an otherwise backward proof. The same syntax is used both to discharge (i.e., prove) a hypothesis and to instantiate a ∀ quantifier. One benefit of this approach is that we avoid the potentially confusing ?left.a metavariable.

In the next example, we use juxtaposition to instantiate a ∀ quantifier:

```python
theorem f5_if (h : ∀n : N, f n = n) :
    f 5 = 5 :=
  by exact h 5
```

If h is the theorem ∀n, f n = n, then h 5 is the theorem f 5 = 5.

The introduction and elimination rules for disjunction (∨) are as follows:

```txt
 Or.inl : ∀b : Prop, ?a → ?a ∨ b
 Or.inr : ∀b : Prop, ?a → b ∨ ?a
Or.elim : ?a ∨ ?b → (?a → ?c) → (?b → ?c) → ?c
```

The ∀ quantifiers in Or.inl (“introduction left”) and Or.inr (“introduction right”) can be instantiated directly by applying the theorem name to the value we want to instantiate with, via simple juxtaposition. Thus, Or.inl False corresponds to the theorem ?a → ?a ∨ False. This is the forward style.

Alternatively, we can invoke apply Or.inl on a goal of the form . . . ⊢ c ∨ d. This sets ?a := c and ?b := d in the theorem. The new subgoal is . . . ⊢ c. This is the backward style.

Both Or.inl and Or.inr are unsafe: If you apply the wrong one of the two, or either of them too early in a proof, you might end up with an unprovable subgoal. This is easy to see if you consider the provable goal ⊢ True ∨ False: applying Or.inr yields the unprovable subgoal ⊢ False.

The Or.elim rule may seem counterintuitive at first glance. In essence, it states that if we have a ∨ b, then to prove an arbitrary c, it suffices to prove c when a holds and when b holds. You can think of $( ? sans(a) -> ? sans(c) ) -> ( ? sans(b) -> ? sans(c) ) -> ? sans(c)$ as a clever trick to express the meaning of disjunction using only implication.

The introduction and elimination rules for equivalence (↔) are as follows:

```txt
Iff.intro : (?a → ?b) → (?b → ?a) → (?a ↔ ?b)
   Iff.mp : (?a ↔ ?b) → ?a → ?b
  Iff.mpr : (?a ↔ ?b) → ?b → ?a
```

The introduction and elimination rules for existential quantification (∃) are

```txt
Exists.intro : ∀w, (?P w → (∃x, ?P x))
 Exists.elim : (∃x, ?P x) → (∀a, ?P a → ?c) → ?c
```

The introduction rule for ∃ can be used to instantiate an existential quantifier with a witness—a value for which the quantifier’s body is true. For example:

```txt
theorem Exists_double_iden :
    ∃n : N, double n = n :=
  by
    apply Exists.intro 0
    rfl
```

Again, we instantiate a ∀ quantifier in a forward fashion: Exists.intro 0 is the theorem ?P 0 → (∃x, ?P x). The rule is unsafe: Choosing the wrong witness for x will result in an unprovable goal. For example, if the goal is ⊢ ∃n, n \> 5 and we take 3 as the witness, we end up with the unprovable subgoal ⊢ 3 \> 5.

The elimination rule for ∃ is reminiscent of that for ∨. Indeed, a fruitful way to think of a quantification ∃n, ?P n is as a possibly infinitary disjunction ?P 0 ∨ ?P 1 ∨ · · · . Similarly, ∀n, ?P n can be thought of as ?P 0 ∧ ?P 1 ∧ · ·

For truth (True), there is only an introduction rule:

= True.intro : True <true-intro-true>

Truth holds no information whatsoever. If it appears as a hypothesis, it is completely useless, and there is no elimination rule that can extract any information from it. The clear tactic, described in Section 3.8 below, can be used to remove such useless hypotheses.

Dually, for falsehood (False), there is only an elimination rule:


$ ( F a l s e . e l i m : F a l s e ) -> ( ? a ) $


There is no way to prove falsehood, but if we somehow have it from somewhere (e.g., from a hypothesis), then we can derive ?anything.

In fact, negation (Not) is defined in terms of implication and falsehood: ¬ a abbreviates a → False. Intuitively, these mean the same. We can think of “not a” as saying that “a would imply something absurd (hence not a).”

Lean’s logic is classical, with support for the law of excluded middle and proof by contradiction:

$( mono(C l a s s i c a l \_ e m : forall a : P r o p \_ a or not a) ) \ ( mono(C l a s s i c a l \_ b y C o n t r a d i c t i o n : ( not ? a -> F a l s e ) -> ? a) )$

Implication (→) and universal quantification (∀) are the proverbial dogs that did not bark. They do not have introduction or elimination rules. Instead, for both of them, the intro tactic is the introduction principle, and application (as in the λ-calculus) is the elimination principle. For example, given the theorems hab: a → b and ha : a, the application hab ha is a theorem stating b.

For proving logic puzzles involving connectives and quantifiers, we advocate a “mindless,” “video game” style of reasoning that relies mostly on basic tactics such as intro and apply. Here are some strategies that often work:

If the goal’s target is an implication P → Q, invoke intro hP to move P into your hypotheses: . . ., hP : P ⊢ Q.

= 3.4. Reasoning about Equality <reasoning-about-equality>

If the goal’s target is a universal quantification ∀x : σ, Q, invoke intro x to move x into the local context: . . ., x : σ ⊢ Q.

Look for a theorem or hypothesis whose conclusion has the same shape as the goal’s target (possibly containing variables that can be matched), and apply it. For example, if the goal’s target is Q and you have a theorem or hypothesis of the form hPQ : P → Q, try apply hPQ.

A negated goal ⊢ ¬ P is syntactically equal to ⊢ P → False up to computation, so you can invoke intro hP to produce the subgoal hP : P ⊢ False. Expanding negation’s definition by invoking rw \[Not\] (described in Section 3.5) is often a good strategy.

Sometimes you can make progress by replacing the goal by False, by entering apply False.elim. As the next step, you would typically apply a theorem or hypothesis of the form P → False or ¬ P.

When you face several choices (e.g., between Or.inl and Or.inr), remember which choices you have made, and backtrack when you reach a dead end or feel that you are not making any progress.

If you suspect that you might have reached a dead end, check whether the goal actually is provable under the given assumptions. Even if you started with a provable theorem statement, the current goal might be unprovable (e.g., if you applied unsafe rules).

= 3.4 Reasoning about Equality <reasoning-about-equality-1>

Equality (=) is also a basic logical constant. It is characterized by the following introduction and elimination rules:

```txt
 Eq.refl : ∀a, a = a
 Eq.symm : ?a = ?b → ?b = ?a
Eq.trans : ?a = ?b → ?b = ?c → ?a = ?c
Eq.subst : ?a = ?b → ?P ?a → ?P ?b
```

The first three theorems are introduction rules specifying that = is an equivalence relation. The fourth theorem is an elimination rule that allows us to replace equals for equals in an arbitrary context, represented by the metavariable ?P.

An example will show some of these rules in action. Below, we apply Eq.trans and Eq.symm to prove a = c using the equations a = b and c = b:

```txt
theorem Eq_trans_symm {α : Type} (a b c : α)
      (hab : a = b) (hcb : c = b) :
    a = c :=
  by
    apply Eq.trans
     exact hab
     apply Eq.symm
      exact hcb
```

Since rewriting in this way is such a common operation, Lean provides a rw tactic to achieve the same result. The tactic will also apply rfl if it becomes applicable:

```txt
theorem Eq_trans_symm_rw {α : Type} (a b c : α)
      (hab : a = b) (hcb : c = b) :
    a = c :=
  by
    rw [hab]
    rw [hcb]
```

A note on parsing: Equality binds more tightly than the logical connectives. Thus, a = b ∧ c = d is read as (a = b) ∧ (c = d).

= 3.5 Rewriting Tactics <rewriting-tactics>

The rewriting tactic rw and its relative simp replace equals for equals. They use equations as left-to-right rewrite rules, replacing occurrences of the left-hand side by the right-hand side.

By default, they operate on the goal’s target, but they can also be used to rewrite hypotheses specified using the at keyword:

```txt
at h1 . . . hn rewrites the specified hypotheses
at *          rewrites all hypotheses and the target
```

= rw <rw>

```txt
rw [theorem-or-constant1,..., theorem-or-constant] [at position]
```

The rw tactic rewrites the goal using one or more equations as left-to-right rewrite rules. It searches for the first subterm that matches the first equation’s left-hand side; once found, all occurrences of that subterm are replaced by the right-hand side. If the equation contains variables, these are instantiated as necessary. To use a theorem in reverse, as a right-to-left rewrite rule, put a short left arrow (←) in front of the theorem’s name. If multiple equations are specified, they are applied in turn.

Thus, given the theorem hg : ∀x, g x = f x and the goal ⊢ h (f a) (g b) (g c), the tactic rw \[hg\] produces the subgoal ⊢ h (f a) (f b) (g c), whereas rw \[←hg\] produces the subgoal ⊢ h (g a) (g b) (g c).

Instead of a theorem, we can also specify the name of a constant. This will attempt to use one of the constant’s defining equations as rewrite rules.

= simp <simp>

```txt
simp [at position]
```

The simp tactic rewrites the goal using a standard set of rewrite rules, called the simp set, exhaustively. Each equation in the simp set is used as a left-to-right rewrite rule. The simp set contains various rules about predefined symbols (e.g., arithmetic and list operators) and can be extended by putting the \@simp attribute on suitable theorems.

```txt
simp [theorem-or-constant1,..., theorem-or-constant] [at position]
```

For the above simp variant, the specified theorems are temporarily added to the simp set. In the theorem list, an asterisk (\*) can be use to represent all hypotheses. The minus sign (-) in front of a theorem name temporarily removes the theorem from the simp set. A powerful incantation that both simplifies the hypotheses and uses the result to simplify the goal’s target is simp \[\*\] at \*.

Given the theorem hg : ∀x, g x = f x and the goal ⊢ h (f a) (g b) (g c), the tactic simp \[hg\] produces the subgoal ⊢ h (f a) (f b) (f c), where both g b and g c have been rewritten. Instead of a theorem, we can also specify the name of a constant. This temporarily adds the constant’s defining equations to the simp set.

At this point, you might wonder, “So what does simp do exactly?” Of course, you could study the source code or look up the scientific literature. But this might not be the most efficient use of your time. In truth, even expert users of proof assistants do not fully understand the behavior of the tactics they use daily. The most successful users adopt a relaxed, sporty attitude, trying tactics in sequence and studying the emerging subgoals, if any, to see if they are on the right path.

As you keep on using simp and other tactics, you will develop some intuition about what kinds of goals they work well on. This is one of the many reasons why interactive theorem proving can be learned only by doing. Often, you will not understand exactly what Lean does—why a tactic succeeds, or fails. Theorem proving can be very frustrating at times. The advice printed in large, friendly letters on the cover of The Hitchhiker’s Guide to the Galaxy applies here: don’t panic.

= 3.6 Proofs by Mathematical Induction <proofs-by-mathematical-induction>

The induction tactic performs structural induction on a value of an inductive type. Structural induction means that the induction follows the structure of the inductive type. For natural numbers constructed from Nat.zero and Nat.succ, structural induction corresponds to standard mathematical induction: To prove p n, it suffices to prove p 0 and ∀k, p k → p (k + 1). Equipped with induction, we can reason about the addition and multiplication operations we defined by recursion in Section 2.2.

Addition is defined by recursion on its second argument. We will prove two theorems, add\_zero and add\_succ, that give us alternative equations that recurse on the first argument. We start with add\_zero:

```txt
theorem add_zero (n : N) :
    add 0 n = n :=
  by
    induction n with
    | zero      => rfl
    | succ n’ ih => simp [add, ih]
```

The induction tactic is followed by two subproofs identified by the constructor they correspond to. In addition, any variables or hypotheses specific to the subproof can be named explicitly after the name of the constructor.

The first case, labeled zero, corresponds to the base case ⊢ add 0 0 = 0. The second case, labeled succ, corresponds to the induction step

```txt
n’ : N, ih : add 0 n’ = n’ ⊢ add 0 (Nat.succ n’) = Nat.succ n’
```

The names n’ and ih specified after succ are the names we give to the argument of Nat.succ and the induction hypothesis, respectively. Other names are possible, but it is conventional to call the induction hypothesis ih.

We can keep on proving theorems by structural induction:

```txt
theorem add_succ (m n : N) :
    add (Nat.succ m) n = Nat.succ (add m n) :=
  by
    induction n with
    | zero      => rfl
    | succ n’ ih => simp [add, ih]
theorem add_comm (m n : N) :
    add m n = add n m :=
  by
    induction n with
    | zero      => simp [add, add_zero]
    | succ n’ ih => simp [add, add_succ, ih]
theorem add_assoc (l m n : N) :
    add (add l m) n = add l (add m n) :=
  by
    induction n with
    | zero      => rfl
    | succ n’ ih => simp [add, ih]
```

Once we have proved that a binary operator is commutative and associative, it is a good idea to let Lean’s automation, notably ac\_rfl, know about this. The following commands achieve this for add:

```txt
instance Associative_add : Std.Associative add :=
  { assoc := add_assoc }

instance Commutative_add : Std.Commutative add :=
  { comm := add_comm }
```

(The instance mechanism will be explained in Chapter 5.) The following example uses the ac\_rfl tactic to reason up to associativity and commutativity of add:

```ocaml
theorem mul_add (l m n : N) :
    mul l (add m n) = add (mul l m) (mul l n) :=
  by
    induction n with
    | zero      => rfl
    | succ n’ ih =>
      simp [add, mul, ih]
      ac_rfl
```

Here are a few hints on how to carry out proofs by induction:

It is usually beneficial to perform induction following the structure of the definition of one of the functions appearing in the goal. In particular, if a function is defined by recursion on its nth argument, it can make sense to perform the induction on that argument.

If the base case of an induction is difficult, this is often a sign that the wrong variable was chosen or that some theorems should be proved first.

= 3.7 Induction Tactic <induction-tactic>

We saw the induction tactic in action above. For reference, we present its full syntax below. In general, every tactic presented in the text of this guide is accompanied by such a syntactic description in a section called “X Tactic” or “X Tactics.”

= induction <induction>

```txt
induction term -with
| constructor1 names1 => tactics1

| constructor names => tacticsn]
```

The induction tactic performs structural induction on the specified term. This gives rise to as many subgoals as there are constructors in the definition of the term’s type. Induction hypotheses are available as hypotheses in the subgoals corresponding to recursive constructors (e.g., Nat.succ or List.cons). The optional names names1, . . . , namesn are used for any emerging variables or hypotheses.

= 3.8 Cleanup Tactics <cleanup-tactics>

The following tactics help us clean up the goal. So far they have not been needed, but they can be helpful during proof exploration.

= clear <clear>

```txt
clear variable-or-hypothesis1 . . . variable-or-hypothesisn
```

The clear tactic removes the specified variables and hypotheses, as long as they are not used anywhere else in the goal.

= rename <rename>

```txt
rename type-of-variable-or-proposition-of-hypothesis => new-name
```

The rename tactic changes the name of a variable or hypothesis.

= 3.9 Summary of Newly Introduced Lean Constructs <summary-of-newly-introduced-lean-constructs>

= Attribute <attribute>

```txt
@[simp]             adds a theorem to the simp set
```

= Proof Command <proof-command>

by

initiates a tactical proof

= Tactics <tactics>

ac\_rfl proves l = r up to associativity and commutativity apply matches the goal’s target against the theorem’s conclusion assumption proves the goal using a hypothesis clear removes a variable or hypothesis from the goal exact proves the goal using the specified theorem induction performs structural induction on a variable of an inductive type intro moves ∀-quantified variables into the goal’s hypotheses rename renames a variable or hypothesis rfl proves l = r up to computation rw rewrites once using the given theorem as a rewrite rule simp rewrites using a set of preregistered rewrite rules exhaustively sorry stands for a missing proof

= Tactic Combinator <tactic-combinator>

focuses on the first subgoal; needs to prove that subgoal
