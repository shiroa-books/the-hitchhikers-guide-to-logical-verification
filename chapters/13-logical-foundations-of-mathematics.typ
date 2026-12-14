#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "Logical Foundations of Mathematics", is-chapter: true)

In this chapter, we dive deeper into the logical foundations of Lean. Most of the features described here are especially relevant for defining mathematical objects and proving theorems about them. For even more details, we refer to Carneiro’s MSc thesis \[5\].

= 12.1 Universes <universes>

In dependent type theory, not only do all terms have a type but also all types have types themselves. We have already seen some occurrences of this. The PAT principle tells us to view proofs as terms and propositions as types. For example, the theorem


$ ( sans(o n A n d . i n t r o : forall a b "," a -> b -> a and b) ) $


is really a term  of type ∀a b, a → b → a ∧ b, which in turn has a type:


$ forall sans(a) sans(b) , sans(a) -> sans(b) -> sans(a) and sans(b) : sans(P r o p) $


What is the type of Prop then? Prop has the same type as virtually all other types we have constructed so far:


$ ( P r o p ) : ( T y p e ) $


What is the type of Type? The simplest solution would be to have Type : Type, but this choice leads to Girard’s paradox, the type theory equivalent of Russel’s paradox. To avoid inconsistencies, we need a fresh, larger type to contain Type, which we call Type 1. Type 1 itself has type Type 2, and so on:


$ ( sans(T y p e) quad : sans(T y p e) mono(1) ) \ ( sans(T y p e) mono(1) : sans(T y p e) mono(2) ) \ ( sans(T y p e) mono(2) : sans(T y p e) mono(3) ) \ ( v d o t s ) $


In fact, Type with no argument is an abbreviation for Type 0. If we want to incorporate Prop in this hierarchy, we can use the syntax Sort u, where Sort 0 is an alias for Prop and Sort (u + 1) is an alias for Type u. The hierarchy is captured by the following typing judgment:


$ overline(upright(C) tack.r upright(S o r t) union : upright(S o r t) (u + 1)) upright(S o l a r) $


All of these types containing other types are called universes, and the u in the expression Sort u is a universe level. Although universe levels look like terms of type N, in fact they are not even terms.

Instead of using Type everywhere, you can make your theorems slightly more general without having to think about universe levels by writing Type \_. Lean then creates a fresh universe variable. This helps maintain the illusion that we work in a convenient logic where Type : Type holds, but without introducing any paradoxes. In practice, Type 0 is large enough for most of computer science and mathematics.

= 12.2 The Peculiarities of Prop <the-peculiarities-of-prop>

Although Prop may seem to fit nicely into the universe hierarchy, it differs from the other universes in several respects.

= 12.2.1 Impredicativity <impredicativity>

When constructing a new type from other types (e.g., α → β from α : Type u and β : Type v), the newly constructed type is more complex than each of its components, and it is natural to put it into the largest universe involved (e.g., α → β : Type (max u v)). This is exactly what Lean does. The following typing rule expresses this idea generally for dependent types:


$ frac(sans(C l -) sigma : sans(T y p e) sans(u) quad sans(C) "," sans(x) : sigma tack.r tau [ sans(x) ] : sans(T y p e) sans(v), sans(C l -) ( sans(x) : sigma ) -> tau [ sans(x) ] : sans(T y p e) sans(( m a x)) sans(u v)) sans(A R R O W - T Y P E) $


This behavior of the Type universes is called predicativity. In general, predicativity means that an object may not be defined in terms of a quantifier ranging over that same object.

However, it is convenient to have Prop behave differently. We would like the expression ∀n : N, n = n to be of type Prop—it is, after all, a proposition. Unfolding the syntactic sugar for ∀, this expression is the same as $( sans(n) : NN ) -> sans(n) = sans(n) .$ . If we had Type instead of Prop, the above typing rule would yield


$ ( sans(n) : NN ) -> sans(n) = sans(n) : sans(T y p e) $


To force expressions such as ∀n : N, n = n to have type Prop anyway, we need a special typing rule for ∀ expressions with a Prop body:


$ frac(sans(C) tack.r sigma : sans(S o r t u) quad sans(C) "," sans(x) : sigma tack.r tau [ sans(x) ] : sans(P r o p), sans(C) tack.r ( forall sans(x) : sigma "," tau [ sans(x) ] ) : sans(P r o p)) sans(A R R O W - P R O P) $


The rule yields


$ forall sans(n) : NN , sans(n) = sans(n) : sans(P r o p) $


as desired. The two typing rules above can be summarized as the single rule

$frac(sans(C l r) sigma : sans(S o r t) sans(u) quad sans(C) "," sans(x) : sigma tack.r tau [ sans(x) ] : sans(S o r t) sans(v), sans(C l r) ( sans(x) : sigma ) -> tau [ sans(x) ] : sans(S o r t) sans(( i m a x)) sans(u v)) sans(A R R O W)$

where imax u 0 = 0 and imax u (v + 1) = max u (v + 1). This behavior is called impredicativity of Prop. In general, impredicativity means that an object may be defined via a quantifier ranging over itself.

= 12.2.2 Proof Irrelevance <proof-irrelevance>

A second difference between Prop and Type is proof irrelevance. It means that any two proofs of the same proposition a are equal:

$& ( mono(t h e o r e m ~ p r o o f \_ i r r e l ~ ( a ~ : ~ P r o p ) ~ ( h _ 1 ~ h _ 2 ~ : ~ a ) ~ : ~) ) \ & ( wide mono(h _ 1 ~ = ~ h _ 2 ~ : = ~) ) \ & ( wide mono(b y ~ \_ r f l) )$

In Lean, this equality is a syntactic equality up to computation, allowing us to use the rfl tactic. When viewing a proposition as a type and a proof as an element of that type, proof irrelevance means that a proposition is either an empty type or has exactly one inhabitant. If the proposition is an empty type, it is false. If the proposition has exactly one inhabitant, it is true. Proof irrelevance is very helpful when reasoning about dependent types, as we will see later in this chapter.

In Section 6.3, we saw a diagram depicting the interpretation of Bool and Prop side by side. The diagram did not take proof irrelevance into account and showed multiple proofs for the same proposition. We now know that this is not accurate. Here is a revised diagram:

#image("/images/inline-007.jpg", alt: "")

If we mentally connect Bool’s two elements (false and true) with Prop’s two types (False and True), we see that Prop is nearly the same as Bool, except that propositions of type Prop can store proofs, in accordance with the PAT principle. The following table summarizes the situation:


$ ( mono(f r u e . i n t r o : T r u e : P r o p) ) \ ( mono(f r a l s e) quad : mono(B o o l) quad : mono(T y p e) ) \ ( mono(t r u e) quad : mono(B o o l) quad : mono(T y p e) ) $


To make proof irrelevance work, Lean must give up the “no confusion” property for inductive predicates. Indeed, various proofs of the same proposition should definitely be “confused.” This concerns only inductive predicates (e.g., Even), not inductive types in general (e.g., List α).

Other systems and logics make different choices. For example, Rocq is proofrelevant by default but compatible with proof irrelevance. Homotopy type theory and other constructive or intuitionistic type theories build on data in equality proofs and are therefore incompatible with proof irrelevance.

= 12.2.3 No Large Elimination <no-large-elimination>

A further difference between Prop and Type is that Prop does not allow large elimination: It is generally impossible to extract information from a proof of a proposition and use it in a program (i.e., a value of a type belonging to Type). After all, because of proof irrelevance, all proofs of a given proposition are equal, so they cannot carry specific information that would distinguish them.

Imagine we could extract information from proofs inside a program. We could for instance use the match construct in function definitions such as the following:

```txt
-- fails
def unsquare (i : Z) (hsq : ∃j, i = j * j) : Z :=
  match hsq with
  | Exists.intro j _ => j
```

The unsquare function takes a square number i and a proof hsq that i is actually a square number and returns the number j before squaring, extracted from the proof. Lean raises the error

```txt
tactic ’induction’ failed, recursor ’Exists.casesOn’ can
only eliminate into Prop
```

If it accepted the definition, we could derive False as follows. Let

```txt
hsq1 := Exists.intro 3 (by linarith)
hsq2 := Exists.intro (-3) (by linarith)
```

be two proofs of ∃j, (9 : Z) = j \* j. Notice that they use different witnesses for j (3 versus -3). We then have unsquare 9 hsq1 = 3 and unsquare 9 hsq2 = -3. Yet, by proof irrelevance, hsq1 = hsq2. Hence, unsquare 9 hsq2 equals 3. But we already determined that it equals -3. This means 3 = -3, a contradiction.

An unfortunate consequence of the absence of large elimination is that we cannot perform rule induction by pattern matching and recursion (Section 4.8). This kind of induction relies on a “measure”—a function to N that assigns a size to the arguments. Without large elimination, the measure cannot be defined meaningfully. This explains why we always use the induction tactic for rule induction.

As a compromise, Lean allows small elimination, which eliminates only into Prop—whereas large elimination can eliminate into an arbitrary large universe Type u. This means we can use match to analyze the structure of a proof, extract existential witnesses, and so on, as long as the match expression itself is in a proof.

As a further compromise, Lean allows large elimination for syntactic subsingletons: types in Prop that can be proved in at most one way. For example, False has no proof, and all proofs of a ∧ b have the form And.intro \_ \_. (Recursively, there might be multiple ways to prove a and b.) More precisely, a syntactic subsingleton is an inductive definition with at most one constructor whose arguments either are Prop or appear as immediate arguments in the result type. When we match h : a ∧ b against And.intro ha hb, no information about h is leaked.

= 12.3 The Axiom of Choice <the-axiom-of-choice>

Lean’s logic includes the axiom of choice, which makes it possible to obtain an arbitrary element of any nonempty type. Consider the following predefined predicate:

```txt
inductive Nonempty (α : Sort u) : Prop
  | intro (val : α) : Nonempty α
```

The predicate states that α has at least one element. To prove Nonempty α, we must provide an α value to Nonempty.intro:

```txt
theorem Nat.Nonempty :
    Nonempty N :=
  Nonempty.intro 0
```

Since Nonempty lives in Prop, large elimination is not available, and thus we cannot extract the element that was used in the proof of Nonempty α.

In Lean, the axiom of choice takes the form of a function that returns an arbitrary α value given a proof of Nonempty α:

```txt
Classical.choice {α : Sort u} : Nonempty α → α
```

We have no way to know whether the returned element is the same element that was used to prove Nonempty α. It will just be an arbitrary element of α.

The constant Classical.choice is noncomputable. If we ask Lean for its value using \#reduce or \#eval, it will refuse to compute it. In other words, proofs may be terms, but they are not necessarily programs. This is one of the reasons why some logicians prefer to work without the axiom of choice. By contrast, the vast majority of mathematicians have no objections against the axiom.

Unlike proof irrelevance and large and small elimination, the axiom of choice is not built into the Lean kernel; it is only an axiom in the core library, and we are free to work without it. Lean requires us to mark definitions with the noncomputable keyword if they use Classical.choice to define constants in Type.

The following tools rely on Classical.choice:

The function Classical.choose, called Hilbert’s choice operator, helps us find a witness of ∃a : α, p a if we do not care which one. Its companion Classical.choose\_spec gives a proof that the witness is indeed a witness.

```txt
     Classical.choose : (∃a : α, p a) → α
Classical.choose_spec : ∀h : (∃a : α, p a), p (Classical.choose h)
```

Intuitively, the choice operator tells us, “Convince me that there exists an element satisfying p, and I will give you such an element.”

We can also derive the traditional axiom of choice:

```txt
Classical.axiomOfChoice (α β : Type) {R : α → β → Prop} :
  (∀x : α, ∃y : β, R x y) → (∃f : α → β, ∀x : α, R x (f x))
```

From the axiom of choice and propositional and functional extensionality (propext, funext), we can derive the law of excluded middle:

```txt
Classical.em : ∀a : Prop, a ∨ ¬ a
```

With the law of excluded middle, every proposition is decidable. This means that we can construct proofs based on a case distinction on whether a certain proposition is true.

= 12.4 Subtypes <subtypes>

Inductive types are a very convenient definitional mechanism when they are applicable, but lots of mathematical constructions do not fit that mold. Lean provides two alternatives to cater for these: subtypes and quotients.

Subtyping is a mechanism to create new types from existing ones. Given a predicate on the elements of a base type, the subtype contains only those elements of the base type that satisfy the predicate. More precisely, the subtype contains element–proof pairs that combine an element of the base type and a proof that the predicate is true for that element.

The following diagram depicts a subtype that was created by keeping two of the base type’s five elements:

#image("/images/inline-008.jpg", alt: "")

Subtyping is useful for those types that cannot be defined as an inductive type. For example, any attempt at defining the type of finite sets along the lines of

```txt
inductive Finset (α : Type) : Type where
  | empty : Finset α
  | insert : α → Finset α → Finset α
```

is doomed, because a given set may have multiple representations. For example, {1, 2} can be represented in any of the following ways, and more:

```python
         Finset.insert 1 (Finset.insert 2 Finset.empty)
         Finset.insert 2 (Finset.insert 1 Finset.empty)
Finset.insert 1 (Finset.insert 1 (Finset.insert 2 Finset.empty))
```

Instead, we can define finite sets as the subtype of (possibly infinite) sets that are finite. In general, subtypes have the syntax


$ \{ v a r i a b l e : b a s e "-" t y p e " // " p r o p e r t y "-" o f "-" v a r i a b l e \} $


We saw an example in Section $4 . 6 ,$ namely, $\{ upright(i) : NN "//" upright(i) <= sans(n) \}$ , which consists of the natural numbers i fulfilling $bold(i) <= sans(n) ,$ where n is fixed in the context. The base type is N, and the property is fun $bold(i) |-> bold(i) <= sans(n) .$ A less suggestive but perhaps less confusing syntax for the same type is  N (fun $bold(i) |-> bold(i) <= sans(n)$ . Our motivating example, the type of finite sets over some type $alpha _ ( r )$ is specified as{A : Set α \/\/ Set.Finite A}, where Set.Finite is True if and only if its argument is finite. Finally, note that any set A over α can be converted to a type {a : α \/\/ a ∈ A}.

= 12.4.1 First Example: Full Binary Trees <first-example-full-binary-trees>

To illustrate subtypes, we will define a type of full binary trees building on the Tree type from Section 5.8. In Section 6.6.3, we introduced a predicate IsFull that is true if each node of a tree has either zero or two child nodes. Based on this type and this predicate, we can construct a subtype FullTree, containing only full binary trees, as follows:

```txt
def FullTree (α : Type) : Type :=
  {t : Tree α // IsFull t}
```

This is syntactic sugar for

```txt
def FullTree (α : Type) : Type :=
  @Subtype (Tree α) IsFull
```

where Subtype is defined as follows:

```txt
inductive Subtype {α : Type} (p : α → Prop) : Type
  | mk : (x : α) → p x → Subtype p
```

Elements of FullTree are essentially dependently typed pairs, where the first component is a tree t and the second component is a proof that t is full. For example, here are the definitions of a nil full binary tree and a full binary tree consisting of a single inner node labeled 6:

```txt
def nilFullTree : FullTree N :=
  Subtype.mk Tree.nil IsFull.nil

def fullTree6 : FullTree N :=
  Subtype.mk (Tree.node 6 Tree.nil Tree.nil)
    (by
       apply IsFull.node
       apply IsFull.nil
       apply IsFull.nil
       rfl)
```

Given a value of type FullTree, we can retrieve its two components via Subtype. val and Subtype.property:

```txt
#reduce Subtype.val fullTree6
#check Subtype.property fullTree6
```

The most appealing aspect of subtypes is that we can lift the operations from the base type to the subtype instead of having to build a library from scratch, as long as they preserve the subtype property. We only need to define “wrappers” around constants from the base type. In general, defining such a wrapper around an operation f on the base type involves three steps:

+ extract the base type values from the wrapper arguments;
+ invoke f on those base type values;
+ encapsulate the result using Subtype.mk, together with a proof that the resulting base type value fulfills the subtype property.

Using this procedure, we can lift Tree functions to FullTree functions if they preserve the property IsFull. For example, to lift the mirror operation from the type Tree → Tree to the type FullTree → FullTree, we must

+ extract the Tree from the wrapper argument;
+ invoke mirror on that Tree;
+ encapsulate the result using Subtype.mk, together with a proof that the resulting Tree fulfills IsFull.

For step 3, we must extract the proof of IsFull from the argument and use the theorem IsFull\_mirror from Section 6.6.3. Putting everything together, we get

```txt
def FullTree.mirror {α : Type} (t : FullTree α) :
    FullTree α :=
  Subtype.mk (LoVe.mirror (Subtype.val t))
    (by
       apply IsFull_mirror
       apply Subtype.property t)
```

The input is an element t of the subtype FullTree. We decompose t into Subtype.val t : Tree and Subtype.property t : IsFull t. We use the earlier mirror function to reverse the tree component of t and use the theorem IsFull\_ mirror, together with the property component of t, to show the condition IsFull (mirror (Subtype.val t)).

Finally, we build a pair containing the resulting tree and the proof that this tree is full using Subtype.mk. The Subtype.mk constructor can be seen both as a pair-like constructor and as a cast from Tree to FullTree, with a second argument that guarantees that the cast is safe.

For proofs about subtypes, the following theorem is useful:

```txt
Subtype.eq : Subtype.val ?a = Subtype.val ?b → ?a = ?b
```

The theorem states that two subtype values are equal if their Subtype.val components are equal. It is crucial that proofs are irrelevant in Lean, because we would not want to have spurious duplicate values in the subtype, differing only in their proofs. Here is how Subtype.eq can be used to prove that the mirror image of the mirror image of a FullTree is the FullTree itself:

```txt
theorem FullTree.mirror_mirror {α : Type}
      (t : FullTree α) :
    (FullTree.mirror (FullTree.mirror t)) = t :=
  by
    apply Subtype.eq
    simp [FullTree.mirror, LoVe.mirror_mirror]
```

Applying the theorem Subtype.eq and unfolding the definition of full\_Tree. mirror yields the subgoal

```ocaml
mirror (mirror (Subtype.val t)) = Subtype.val t
```

which matches the statement of the theorem mirror\_mirror from Section 5.8.

= 12.4.2 Second Example: Vectors <second-example-vectors>

As a second example, consider the following definition of vectors:

```scala
def Vector (α : Type) (n : N) : Type :=
  {xs : List α // List.length xs = n}
```

A vector is defined as a list of a given length. With lists, there is only one type for a list of all lengths. For vectors, we have one dedicated type for every length of a vector. The advantage of this scheme is that operations such as addition and scalar product of vectors need the two vectors involved to have the same length. We saw a less practical definition of vectors in Section 5.10.

Vectors can be built from lists using Subtype.mk:

```txt
def vector123 : Vector Z 3 :=
  Subtype.mk [1, 2, 3] (by rfl)
```

Basic operations on vectors can be defined by decomposing vectors with Subtype. val and Subtype.property, manipulating the underlying lists, and then recomposing them with Subtype.mk. For example, we can define the componentwise negation of an integer vector as follows:

```ocaml
def Vector.neg {n : N} (v : Vector Z n) : Vector Z n :=
  Subtype.mk (List.map Int.neg (Subtype.val v))
    (by
       rw [List.length_map]
       exact Subtype.property v)
```

We use the function List.map to negate every entry of the underlying list and the theorem List.length\_map to show that this does not change the list’s length. Using Subtype.eq, we can prove the following theorem about Vector.neg:

```txt
theorem Vector.neg_neg (n : N) (v : Vector Z n) :
    Vector.neg (Vector.neg v) = v :=
  by
    apply Subtype.eq
    simp [Vector.neg]
```

The application of Subtype.eq reduces the goal to showing the corresponding property on the underlying lists. We can then use simp to finish the proof.

= 12.5 Quotient Types <quotient-types>

Quotients are a powerful construction in mathematics used to define Z, R, and many other sets. Lean supports quotient types, the counterpart on types. Like subtyping, quotienting constructs a new type from an existing type. Unlike a subtype, a quotient type contains all of the elements of the base type, except that some elements that are different in the base type may be considered equal in the quotient type. In mathematical terms, the quotient type is isomorphic to a partition of the base type. The following diagram shows a quotient type built from a three-way partition:

#image("/images/inline-009.jpg", alt: "")

base type

#image("/images/inline-010.jpg", alt: "")

subtype

#image("/images/inline-011.jpg", alt: "")

quotient type

The depicted quotient type has only three elements, represented by grayed ellipses. Each of these elements corresponds to one or more base type elements.

The prerequisites to construct a quotient type are a base type τ and an equivalence relation R : τ → τ → Prop specifying which elements of the base type will be considered equal in the quotient. To construct the quotient type, we first need to prove that R is an equivalence relation on τ. A type τ equipped with an equivalence relation is called a setoid. In Lean, Setoid is a type class. We can declare an instance using the command

```txt
instance τ.Setoid : Setoid τ :=
  { r    := R
    iseqv :=
      { refl := .
       symm :=
       trans := . . . } }
```

where the ellipses stand for missing proofs of the respective properties. In addition, this instance declaration introduces the notation a ≈ b for R a b. More importantly, we can now use the quotient type Quotient τ.Setoid.

Every element a : τ belongs to some element in Quotient τ.Setoid, given by Quotient.mk τ.Setoid a, where


$ ( Q u o t i e n t \_ m k ) \{ alpha : mono(T y p e) \} -> ( sans(s) : mono(S e t o i d) alpha ) -> alpha -> ( Q u o t i e n t ) sans(s) $


The expression Quotient.mk τ.Setoid a is quite a mouthful. Fortunately, Lean lets us abbreviate it to \[a\].

The following axiom guarantees that pairs of elements for which R holds are indeed equal in the quotient type:


$ ( Q u o t i e n t \_ s o u n d \{ a ~ b : tau \} : a approx b -> [ a ] = [ b ] ) $


A theorem states the converse:


$ ( Q u o t i e n t \_ e x a c t \{ a b : tau \} : [ a ] = [ b ] -> a approx b ) $


Finally, we can lift functions of type τ → υ, where υ is some arbitrary type, to Quotient τ.Setoid → υ using Quotient.lift, which satisfies the following syntactic equality up to computation. Given some f : τ → υ such that h : ∀a b, a ≈ b → f a = f b, we have


$ mono(Q u o t i e n t \_ l i f t f h [ overline(( a )) ] = f overline(( a ))) $


for all a : τ. The argument h is a proof that f is compatible with ≈; in other words, it does not distinguish between ≈-equivalent arguments.

= 12.5.1 First Example: Integers <first-example-integers>

As a first example of a quotient type, we will construct the integers. A convenient approach is to construct a quotient over pairs of natural numbers. The idea is that a pair (p, n) of natural numbers represents the integer p - n. In this way, we can represent all nonnegative integers p by (p, 0) and all negative integers - n by (0, n). We also get many more representations of the same integers; for example, (7, 0), (8, 1), (9, 2), and (10, 3) all represent the integer 7.

First, we need to register the equivalence relation that we want to use. We want two pairs $( sans(p) _ ( 1 ) , sans(n) _ ( 1 ) )$ and $( sans(p) _ ( 2 ) , sans(n) _ ( 2 ) )$ to be equal when $p _ ( 1 ) - n _ ( 1 )$ and $p _ ( 2 ) - n _ ( 2 )$ yield the same integer. However, the condition $p_(1)-n_(1)=p_(2)-n_(2)$ does not work because subtraction on N is ill-behaved $( upright(e . g .) , upright(o - 1) = upright(o) )$ . Instead, we use the condition $p_(1) + n_(2) = p_(2) + n_(1)$ , which relies on addition.

We provide the definition of our equivalence relation, followed by a proof that it is reflexive, symmetric, and transitive:

```txt
     instance Int.Setoid : Setoid (N × N) :=
       { r :=
           fun pn₁ pn₂ : N × N →
             Prod.fst pn1 + Prod.snd pn2 =
             Prod.fst pn2 + Prod.snd pn1
         iseqv :=
          { refl :=
               by
                intro pn
                rfl
             symm :=
              by
                intro pn1 pn2 h
                 rw [h]
             trans :=
              by
                intro pn1 pn2 pn3 h12 h23
                linarith } }
We can now write ≈ for the equivalence relation:
     theorem Int.Setoid_Iff (pn1 pn2 : N × N) :
         pn1 ≈ pn2 ↔
         Prod.fst pn1 + Prod.snd pn2 =
        Prod.fst pn2 + Prod.snd pn1 :=
       by rfl
   We can then define the integers as
     def Int : Type :=
       Quotient Int.Setoid
   We can define the integer zero as
     def Int.zero : Int :=
       [(0, )]
In fact, any term of the form [(m, m)] represents zero:
     theorem Int.zero_Eq (m : N) :
         Int.zero = (m, m) :=
       by
         rw [Int.zero]
         apply Quotient.sound
         rw [Int.Setoid_Iff]
         simp
   Next, we define addition on our new integers. To de Next, we define addition on our new integers. To define functions on a quo-
tient type, we cannot simply define them by pattern m
```

tient type, we cannot simply define them by pattern matching, as for inductive types. Instead, we define the function on the base type first and then lift the definition to the quotient. To achieve this, we must prove that the definition of the function f does not depend on the chosen representative of an equivalence class $( sans(i . e . "," a approx b -> f a = f b) )$ The functions Quotient.lift (for unary functions) and Quotient.lift2 (for binary functions) can be used to lift functions in this way.

Addition can be defined as adding the pairs of natural numbers componentwise. We then need to provide a proof that this can be lifted to a function on the quotient by showing that $sans(p n _ ( 1 )) approx sans(p n _ ( 1 )) ^ ( ' )$ and $sans(p n _ ( 2 )) approx sans(p n _ ( 2 )) ^ ( ' )$ imply

```python
      [(prod.fst pn₁ + prod.fst pn₂ , prod.snd pn₁ + prod.snd pn₂ )
    = [(prod.fst pn₁'+ prod.fst pn₂', prod.snd pn₁'+ prod.snd pn₂')
Formally:
     def Int.add : Int → Int → Int :=
       Quotient.lift2
         (fun pn₁ pn₂ : N × N →
            [(Prod.fst pn₁ + Prod.fst pn₂,
              Prod.snd pn₁ + Prod.snd pn₂))
         (by
            intro pn1 pn2 pn1’ pn2’ h1 h2
            apply Quotient.sound
            rw [Int.Setoid_Iff] at *
            linarith)
```

The resulting function Int.add has the intended behavior:

```python
theorem Int.add_Eq (p1 n1 p2 n2 : N) :
    Int.add [(p₁, n₁) [(p₂, n₂) =
    [(p₁ + P₂, n₁ + n₂) :=
  by rfl
```

It would be very convenient if Lean let us enter this theorem as the definition of Int.add in the first place, presumably with the following syntax:

```haskell
-- fails
def Int.add : Int → Int → Int
  I [(p₁, n₁), [(p₂, n₂) => [(p₁ + p₂, n₁ + n₂)
```

This would be a nice and intuitive syntax, but without a proof that the definition is compatible with ≈, we could define nonsensical functions and use them to derive False. For example, we could define

```txt
-- fails
def Int.fst : Int → N
  | [(p, n)] => p
```

Notice that Int.fst \[(0, 0) = 0 and Int.fst \[(1, 1)∏ = 1. However, since \[(0, 0) = \[(1, 1)∏, we get 0 = 1, a contradiction.

We can use the characteristic theorem Int.add\_Eq to prove other theorems about Int.add, such as

```python
theorem Int.add_zero (i : Int) :
    Int.add Int.zero i = i :=
```

= 12.5. Quotient Types <quotient-types-1>

```txt
by
  induction i using Quotient.inductionOn with
  | h pn =>
    cases pn with
    | mk p n => simp [Int.zero, Int.add]
```

We invoke the induction tactic with Quotient.inductionOn as the induction principle to perform a case distinction on i, replacing i by \[pn\], where pn is an arbitrary value of the base type N × N. Then we perform a case distinction on pn, obtaining a pair (p, n). Finally, we simplify the goal, using the definition of Int.zero and the characteristic equation of Int.add.

= 12.5.2 Second Example: Unordered Pairs <second-example-unordered-pairs>

Unordered pairs are pairs for which no distinction is made between the first and second components. They are usually written {a, b}. We will introduce the type UPair α of unordered pairs over α as the quotient of pairs (a, b) with respect to the relation “contains the same elements as”:

```txt
     instance UPair.Setoid (α : Type) : Setoid (α × α) :=
       { r :=
           fun ab₁ ab₂ : α × α →
            ({Prod.fst ab1, Prod.snd ab1} : Set α) =
             ({Prod.fst ab2, Prod.snd ab2} : Set α)
         iseqv :=
           { refl := by simp
             symm := by aesop
            trans := by aesop } }
     theorem UPair.Setoid_Iff {α : Type} (ab1 ab2 : α × α) :
         ab1 ≈ ab2 ↔
         ({Prod.fst ab1, Prod.snd ab1} : Set α) =
         ({Prod.fst ab2, Prod.snd ab2} : Set α) :=
       by rfl

     def UPair (α : Type) : Type :=
       Quotient (UPair.Setoid α)
   It is easy to prove that our pairs are really unordered:
     theorem UPair.mk_symm {α : Type} (a b : α) :
         ((a, b) : UPair α) = [(b, a) :=
       by
        apply Quotient.sound
         rw [UPair.Setoid_Iff]
        aesop
   Another representation of unordered pairs is as sets of cardinality 1 or 2. The
following operation converts UPair α values to that representation:
     def Set_of_UPair {α : Type} : UPair α → Set α :=
       Quotient.lift (fun ab : α × α → {Prod.fst ab, Prod.snd ab})
        (by
```

```txt
intro ab1 ab2 h
rw [UPair.Setoid_Iff] at *
exact h)
```

= 12.5.3 Alternative Definitions via Normalization and Subtyping <alternative-definitions-via-normalization-and-subtyping>

Each element of a quotient type correspond to a class of ≈-equivalent elements of the base type. If there exists a systematic way to obtain a canonical representative for each ≈-equivalence class, we can use a subtype instead of a quotient, keeping only the canonical representatives and filtering out the other elements.

Consider the quotient type Int of integers constructed above. We observed that (7, 0), (8, 1), (9, 2), and (10, 3) all represent the integer 7, but intuitively (7, 0) seems preferable to the others. We will say that a pair (p, n) is canonical if p or n is 0:

```txt
inductive Int.IsCanonical : N × N → Prop where
  | nonpos {n : N} : Int.IsCanonical (0, n)
  | nonneg {p : N} : Int.IsCanonical (p, 0)
```

The integers then consist of the canonical pairs of natural numbers:

```txt
def Int : Type :=
  {pn : N × N // Int.IsCanonical pn}
```

Clearly, each integer can be represented in one and only one way. Operations on integers such as + and \* must then provide canonical results. Fortunately, normalizing pairs of natural numbers is easy:

```txt
def Int.normalize : N × N → N × N
  | (p, n) => if p ≥ n then (p - n, 0) else (0, n - p)
```

```txt
theorem Int.IsCanonical_normalize (pn : N × N) :
    Int.IsCanonical (Int.normalize pn)
```

For unordered pairs, there is no obvious normal form, except to always put the smaller element first (or last). This requires a linear order ≤ on α:

```txt
def UPair.IsCanonical {α : Type} [LinearOrder α] :
    α × α → Prop
  | (a, b) => a ≤ b
```

```scala
def UPair (α : Type) [LinearOrder α] : Type :=
  {ab : α × α // UPair.IsCanonical ab}
```

Returning to Int.IsCanonical, we note that there are two proofs that (0, 0) is canonical, using either Int.IsCanonical.nonpos or Int.IsCanonical.nonneg. This is not an issue because by proof irrelevance these proofs must be equal.

= 12.6 Summary of Newly Introduced Lean Constructs <summary-of-newly-introduced-lean-constructs>

= Declaration <declaration>

noncomputable prefixes noncomputable declarations

= Constants <constants>

Classical.choice function that returns an arbitrary element of a nonempty type Classical.choose function that returns a witness given a proof of an ∃ Quotient function that creates a quotient type of a given setoid instance Quotient.lift function that lifts a unary function to a quotient type Quotient.lift2 function that lifts a binary function to a quotient type Setoid type class for a type with an equivalence relation on it Sort u universe at level u Subtype.mk function that constructs a subtype value Subtype.property function that extracts the property from a subtype value Subtype.val function that extracts the base value from a subtype value

= Notations <notations>

{x : α \/\/ P\[x\]} subtype of all x in α fulfilling P\[x\] ≈ equivalence relation on a setoid (used for quotienting) Prop abbreviation for Sort 0 Type u abbreviation for Sort (u + 1)

= Theorems <theorems>

Classical.axiomOfChoice traditional axiom of choice Classical.choose\_spec characteristic property of Classical.choose Quotient.exact equality on quotient type implies ≈ on base type Quotient.inductionOn induction principle on a quotient type value Quotient.sound ≈ on base type implies equality on quotient type Subtype.eq equality on base type implies equality of subtype
