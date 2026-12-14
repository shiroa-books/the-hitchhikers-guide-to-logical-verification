#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "13. Basic Mathematical Structures", is-chapter: true)

In this chapter, we introduce definitions and proofs about basic mathematical structures such as groups, fields, and linear orders.

= 13.1 Type Classes over a Single Binary Operator <type-classes-over-a-single-binary-operator>

In mathematics, a group is a set G with a binary operator · $dot : ( sans(G) ) times ( sans(G) ) -> ( sans(G) )$ fulfilling the following properties, called group axioms:

associativity: for all $a , b , c in G ,$ we have $( a dot b ) dot c = a dot ( b dot c ) ;$

identity element: there exists an element $p m b ( e ) in p m b ( G )$ such that for all $( p m b a ) in ( p m b G ) ,$ we have $e dot a = a ;$

inverse element: for each $( p m b a ) in ( p m b G ) ,$ there exists an inverse element denoted $a ^ ( - 1 )$ such that $a^(-1) dot a = e.$

In Lean, a type class for groups could be defined as follows:

```txt
class Group (α : Type) where
  mul        : α → α → α
  one        : α
  inv        : α → α
  mul_assoc : ∀a b c, mul (mul a b) c = mul a (mul b c)
  one_mul    : ∀a, mul one a = a
  mul_left_inv : ∀a, mul (inv a) a = one
```

However, this is not the official definition. Groups are part of a larger hierarchy of algebraic structures.

Group operations can be written multiplicatively (with operator ∗, identity element 1, and inverse element $a ^ ( - 1 )$ or additively (with operator +, identity element 0, and inverse element −a). This is why Lean offers two type classes for groups: the multiplicative Group and the additive AddGroup. They are essentially the same but use different names for their constants and properties.

Any type that satisfies the group axioms can be registered as a Group or Add-Group. To illustrate this, we will define the type Int2 of integers modulo 2, also known as $ZZ / 2 ZZ$ or $ZZ _ ( 2 _ ( i ) )$ , and register it as an AddGroup. The type Int2 has two elements:

```txt
inductive Int2 : Type where
  | zero
```

Addition is defined as follows:

```txt
def Int2.add : Int2 → Int2 → Int2
  | Int2.zero, a       => a
  | Int2.one, Int2.zero => Int2.one
  | Int2.one, Int2.one => Int2.zero
```

To instantiate AddGroup, we need to provide the following constants and properties:

```txt
            add : α → α → α
           zero : α
            neg : α → α
     add_assoc : ∀a b c, add (add a b) c = add a (add b c)
      zero_add : ∀a, add zero a = a
      add_zero : ∀a, add a zero = a
neg_add_cancel : ∀a, add (neg a) a = zero
          nsmul : N → α → α
          zsmul : Z → α → α
```

The constants AddGroup.add, AddGroup.zero, and AddGroup.neg correspond to the binary operator, the identity element, and the inverse. The properties AddGroup.add\_assoc, AddGroup.zero\_add, and AddGroup.neg\_add\_cancel correspond to the three group axioms. For technical reasons, we must also prove the redundant property AddGroup.add\_zero and provide the definitions AddGroup. nsmul and AddGroup.zsmul of n-fold addition.

The type Int2 can be registered as a group as follows:

```txt
instance Int2.AddGroup : AddGroup Int2 :=
  { add            := Int2.add
    zero           := Int2.zero
    neg            := fun a → a
    add_assoc     :=
      by
        intro a b c
        cases a <;>
          cases b <;>
          cases c <;>
         rfl
    zero_add      :=
      by
        intro a
        cases a <;>
          rfl
    add_zero      :=
      by
        intro a
        cases a <;>
          rfl
    neg_add_cancel :=
```

```ocaml
  by
    intro a
    cases a <;>
      rfl
nsmul         :=
  @nsmulRec Int2 (Zero.mk Int2.zero) (Add.mk Int2.add)
zsmul         :=
  @zsmulRec Int2 (Zero.mk Int2.zero) (Add.mk Int2.add)
    (Neg.mk (fun a → a))
    (@nsmulRec Int2 (Zero.mk Int2.zero) (Add.mk Int2.add)) }
```

For AddGroup.nsmul and AddGroup.zsmul, we use default definitions provided by mathlib.

Thanks to the above type class instance, we can now write 0, +, -, and more:

```txt
#reduce Int2.one + 0 - 0 - Int2.one
```

The algebraic hierarchy contains further type classes with one binary operator. The main ones are listed below:

#table(
  columns: 3,
  [Type class], [Properties], [Examples], [Semigroup], [associativity of \*], [R, Q, Z, N], [Monoid], [Semigroup with unit 1], [R, Q, Z, N], [LeftCancelSemigroup], [Semigroup with c \* a = c \* b → a = b], [], [RightCancelSemigroup Group], [Semigroup with a \* c = b \* c → a = b Monoid with inverse -1], []
)

For most of these structures, commutative versions (where a · b = b · a for all elements $a , b$ are available: CommSemigroup, CommMonoid, CommGroup. The structures also all have additive counterparts prefixed with Add:

#table(
  columns: 3,
  [Type class], [Properties], [Examples], [AddSemigroup], [associativity of +], [R, Q, Z, N], [AddMonoid], [AddSemigroup with unit o], [R, Q, Z, N], [AddLeftCancelSemigroup], [AddSemigroup with c + a = c + b → a = b], [R, Q, Z, N], [AddRightCancelSemigroup], [AddSemigroup with a + c = b + c → a = b], [R, Q, Z, N], [AddGroup], [AddMonoid with inverse -], [R, Q, Z]
)

Although the additive type classes are merely copies of their multiplicative counterparts, they are crucial when constructing algebraic structures with more than one binary operator such as rings and fields. To avoid duplicating all theorems and definitions based on the multiplicative type classes, the copying process is automated via metaprograms.

An example instance of AddMonoid is the type List α with the empty list \[\] as zero and the append operator ++ as addition:

```txt
instance List.AddMonoid {α : Type} : AddMonoid (List α) :=
  { zero     := []
```

```txt
add       := fun xs ys → xs ++ ys
add_assoc := List.append_assoc
zero_add := List.nil_append
add_zero := List.append_nil
nsmul :=
  @nsmulRec (List α) (Zero.mk [])
    (Add.mk (fun xs ys → xs ++ ys))}
```

We could continue and register List α with \[\] and ++ as an AddLeftCancelSemigroup and an AddRightCancelSemigroup.

The diagram below illustrates the relationships between some of these type classes. In this and the following diagrams, an arrow from X to Y means “X inherits all constants and properties from Y.”

#image("/images/inline-012.jpg", alt: "")

= 13.2 Type Classes over Two Binary Operators <type-classes-over-two-binary-operators>

The additive and multiplicative structures are amalgamated to form more complex structures over two binary operators. One of these is field. A field F is defined by the following properties:

F forms a commutative group under an operator +, called addition, with identity element 0.

$F b a c k s l a s h \{ 0 \}$ forms a commutative group under an operator ∗, called multiplication.

Multiplication distributes over addition—i.e., a ∗ (b + c) = a ∗ b + a ∗ c for all $a , b , c in F .$

By running \#print Field, we can display all constants and properties required by Field. Again, the type class includes some redundant properties and definitions due to its construction.

We will now show that Int2 is a field by instantiating the Field type class with it. First, we must define multiplication on Int2:

```txt
def Int2.mul : Int2 → Int2 → Int2
  | Int2.one, a => a
  | Int2.zero, _ => Int2.zero
```

To declare Int2 as a field, we can reuse the instance Int2.AddGroup that we defined above using the syntax Int2.AddGroup with. We can prove the remaining properties as follows:

```txt
instance Int2.Field : Field Int2 :=
  { Int2.AddGroup with
    one           := Int2.one
   mul            := Int2.mul
   inv           := fun a → a
    add_comm      :=
     by
       intro a b
       cases a <;>
         cases b <;>
         rfl
    exists_pair_ne :=
     by
       apply Exists.intro Int2.zero
       apply Exists.intro Int2.one
       simp
    zero_mul     :=
     by
       intro a
       rfl
    mul_zero      :=
     by
       intro a
       cases a <;>
         rfl
    one_mul       :=
     by
       intro a
       rfl
   mul_one        :=
     by
       intro a
       cases a <;>
         rfl
    mul_inv_cancel :=
     by
       intro a h
       cases a
        apply False.elim
         apply h
         rfl
       · rfl
    inv_zero     := by rfl
   mul_assoc      :=
     by
       intro a b c
       cases a <;>
       cases b <;>
       cases c <;>
```

```txt
    rfl
mul_comm       :=
  by
    intro a b
    cases a <;>
      cases b <;>
      rfl
left_distrib  :=
  by
    intro a b c
    cases a <;>
      cases b <;>
      rfl
right_distrib :=
  by
    intro a b c
    cases a <;>
      cases b <;>
      cases c <;>
      rfl
nnqsmul        :=
nnqsmul_def    :=
  by
    intro a b
    rfl
qsmul          :=
qsmul_def :=
  by
    intro a b
    rfl
nnratCast_def :=
  by
    intro q
    rfl }
```

With this type class instantiation in place, we can now use the notations 1, \*, \/, and more:

```lisp
#reduce (1 : Int2) * 0 / (0 - 1)
```

This command prints Int2.zero. The type annotation : Int2 is necessary here to tell Lean that we want to calculate in Int2 and not in N, the default. We can even use arbitrary numerals in Int2. For example, the numeral 3 is interpreted as 1 + 1 + 1, which is the same as 1 in Int2:

```lisp
#reduce (3 : Int2)
```

This command prints Int2.one.

Besides Field, there are many more type classes for structures with two binary operators. These are the main ones:

#table(
  columns: 3,
  [Type class], [Properties], [Examples], [Semiring], [Monoid and AddCommMonoid with distributivity], [R, Q, Z, N], [CommSemiring], [Semiring with commutativity of\*], [R, Q, Z, N], [Ring], [Monoid and AddCommGroup with distributivity], [R, Q, Z], [CommRing], [Ring with commutativity of\*], [R, Q, Z], [DivisionRing], [Ring with multiplicative inverse], [R, Q], [Field], [DivisionRing with commutativity of\*], [R, Q]
)

The graph below illustrates the relationships between these type classes.

#image("/images/inline-013.jpg", alt: "")

The Field type class requires the property ∀a, a \/ 0 = 0. This is simply a convention to make division a total function. Mathematicians would regard division as a partial function. There is no harm in totalizing a partial function in this way.

Once we have instantiated the type classes with a specific type, we can use the ring tactic to normalize terms containing operators on that type. For example:

$& ( mono(t h e o r e m r i n g \_ e x a m p l e ( a b : I n t 2 ) :) ) \ & ( quad mono(( a + b )) mono(and) mono(3) = mono(a) mono(and) mono(3) + mono(3) s t a r mono(a) mono(and) mono(2) s t a r mono(b) + mono(3) s t a r mono(a) s t a r mono(b) mono(and) mono(2) + mono(b) mono(and) mono(3) ) \ & ( quad : = quad mono(b y) mono(r i n g) )$

This tactic is available for any type that is declared as a field or more generally as a commutative semiring.

= 13.3 Coercions <coercions>

When combining numbers from N, Z, Q, and R in the same theorems, we may want to cast from one type to another. For example, given a natural number, we may need to convert it to an integer. Consider the following theorem and notice the type of the arguments of multiplication:

```txt
theorem neg_mul_neg_Nat (n : N) (z : Z) :
    (- z) * (- n) = z * n :=
  by simp
```

Surprisingly, this statement does not lead to an error, although negation - n is not defined on n : N, and multiplication of z : Z and n : N is not defined.

The diagnostic command \#check neg\_mul\_neg\_Nat tells us what happened:

$( sans(n e g \_ m u l \_ n e g \_ N a t) ) : forall ( ( sans(n) ) : ( NN ) ) ( ( sans(z) ) : ( ZZ ) ) , mono(\_ z) s t a r mono(\_ + n) = mono(\_ z) s t a r mono(\_ + n)$

Lean has a mechanism to introduce coercions, denoted by ↑ or coe, when necessary. This coercion operator can be set up to provide implicit conversions between arbitrary types. Many coercions are already in place, including these:

coe : N → α casts N to another semiring α;

```txt
coe : Z → α casts Z to another ring α;
```

coe : Q → α casts Q to another division ring α.

We can provide type annotations to document our intentions or help Lean figure out where to place the coercions, as in the following example:

```txt
theorem neg_Nat_mul_neg (n : N) (z : Z) :
    (- n : Z) * (- z) = n * z :=
  by simp
```

In proofs involving coercions, the norm\_cast tactic can be convenient. It helps with goals such as ⊢ m n : N, h : ↑m = ↑n ⊢ m = n in

```txt
theorem Eq_coe_int_imp_Eq_Nat (m n : N)
      (h : (m : Z) = (n : Z)) :
    m = n :=
  by norm_cast at h
```

Similarly, it helps with the goal ⊢ m n : N ⊢ ↑m + ↑n = ↑(m + n) in

```ocaml
theorem Nat_coe_Int_add_eq_add_Nat_coe_Int (m n : N) :
    (m : Z) + (n : Z) = ((m + n : N) : Z) :=
  by norm_cast
```

The norm\_cast tactic relies on theorems such as the following:

```txt
Nat.cast_add : ∀a b : N, ↑(a + b) = ↑a + ↑b
Int.cast_add : ∀a b : Z, ↑(a + b) = ↑a + ↑b
Rat.cast_add : ∀a b : Q, ↑(a + b) = ↑a + ↑b
```

= 13.4 Normalization Tactics <normalization-tactics>

The algebraic tactic ring and the coercion tactic norm\_cast work by normalization: They rewrite expressions in the hope that they become syntactically equal, at which point equality is trivial to prove. Like rw and simp, they produce a subgoal when they make some progress but do not fully prove the goal.

The optional position argument is as for the rewriting tactics (Section 3.5).

= ring <ring>

```txt
ring [at position]
```

The ring tactic proves equalities over commutative rings and semirings (such as N, Z, Q, and R) by normalizing expressions and syntactically comparing the result.

= norm\_cast <norm-cast>

```python
norm_cast [at position]
```

The norm\_cast tactic moves coercions towards the outside of expressions, as a form of simplification.

= 13.5 Lists, Multisets, and Finite Sets <lists-multisets-and-finite-sets>

We have seen many examples of how lists can be used in previous chapters. But when making a new definition or stating a new theorem, we should also reflect on alternatives such as multisets and finite sets.

Consider the following definition, based on the binary trees we introduced in Section 5.8:

```ruby
def List.elems : Tree N → List N
  | Tree.nil       => []
  | Tree.node a l r => a :: List.elems l ++ List.elems r
```

This function returns a list of all the elements occurring in the tree. It traverses the tree depth first, from left to right. But for some applications, we might not care about the order of the elements.

This is where multisets come into play. For multisets, we have{3, 2, 1, 2} = {1, 2, 2, 3} , whereas the two lists \[3, 2, 1, 2\] and \[1, 2, 2, 3\] are different. Multisets are defined as the quotient type over lists up to reordering. We can redo the above definition using multisets as follows:

```scala
def Multiset.elems : Tree N → Multiset N
  | Tree.nil       => ∅
  | Tree.node a l r =>
    {a} ∪ Multiset.elems l ∪ Multiset.elems r
```

Using this definition, we can prove that Multiset.elems t = Multiset.elems (mirror t), whereas List.elems t = List.elems (mirror t) does not hold in general.

For some applications, we might want to go a step further and ignore not only the order but also how often each element occurs in the tree, distinguishing only between occurrence and nonoccurrence. This is where finite sets, or finsets, come into play. On finsets, we have {3, 2, 1, 2} = {1, 2, 3}. Finsets are defined as the subtype of multisets that do not contain any repeated elements. (Another possible definition would have been as the subtype of sets that are finite.) We can redo the definition above using finsets as follows:

```txt
def Finset.elems : Tree N → Finset N
  | Tree.nil       => ∅
  | Tree.node a l r => {a} ∪ Finset.elems l ∪ Finset.elems r
```

For lists and multisets, Lean offers sum and product operators to add or multiply all of the elements. Below, the first two commands print 9, and the last two print 24:

```asm
#eval List.sum [2, 3, 4]
#eval Multiset.sum ({2, 3, 4} : Multiset N)
```

```asm
#eval List.prod [2, 3, 4]
#eval Multiset.prod ({2, 3, 4} : Multiset N)
```

These operators require the type of the elements to be declared as an instance of AddMonoid for sum or Monoid for product. The Multiset version also requires an instance declaration for AddCommMonoid or CommMonoid because the result cannot depend on the order of adding or multiplying the elements.

= 13.6 Order Type Classes <order-type-classes>

Many of the structures introduced above can be ordered. For example, the familiar order on the natural numbers can be defined as

```txt
inductive Nat.le : N → N → Prop where
  | refl : ∀a : N, Nat.le a a
  | step : ∀a b : N, Nat.le a b → Nat.le a (b + 1)
```

This is an example of a linear order. A linear order (or total order) is a binary relation ≤ such that for all a, b, and c, the following properties hold:

reflexivity: a ≤ a;

transitivity: if $a <= b$ and $b <= c ,$ then $a <= c _ ( r ) ^ ( s t a r )$

antisymmetry: if $a <= b$ and $b <= a ,$ then a = b;

totality: a ≤ b or b ≤ a.

If a relation has the first three properties, it is a partial order. An example is the subset relation ⊆ on sets, finite sets, or multisets. If a relation has the first two properties, it is a preorder. An example is comparing lists by their lengths.

In Lean, there are type classes for the different kinds of orders: LinearOrder, PartialOrder, and Preorder. The Preorder class has one constant and two properties:

```txt
       le : α → α → Prop
 le_refl : ∀a : α, le a a
le_trans : ∀a b c : α, le a b → le b c → le a c
```

The PartialOrder class has the additional property

```txt
le_antisymm : ∀a b : α, le a b → le b a → a = b
```

and LinearOrder has the additional property

```txt
le_total : ∀a b : α, le a b ∨ le b a
```

We can declare the preorder on List α that compares lists by their lengths as follows:

```ocaml
instance List.length.Preorder {α : Type} : Preorder (List α) :=
  { le := fun xs ys → List.length xs ≤ List.length ys
    lt := fun xs ys → List.length xs < List.length ys
    le_refl :=
      by
        intro xs
        apply Nat.le_refl
    le_trans :=
      by
        intro xs ys zs
        exact Nat.le_trans
    lt_iff_le_not_ge :=
      by
        intro a b
        exact Nat.lt_iff_le_not_le }
```

Complete lattices, which we discussed in Chapter 11, are formalized as another type class, CompleteLattice, which extends PartialOrder.


$ ( mono(P r e o r d e r) x l e f t a r r o w ( quad ) mono(P a r t i a l o r d e r) x l e f t a r r o w ( quad ) mono(L i n e a r O r d e r) ) \ ( quad b i g w e d g e ) \ ( quad mono(C o m p l e t e L a t t i c e) ) $


Finally, Lean provides type classes that combine orders and algebraic structures: OrderedCancelCommMonoid, OrderedCommGroup, OrderedSemiring, Linear-OrderedSemiring, LinearOrderedCommRing, LinearOrderedField. All these mathematical structures relate ≤ and \< with the constants 0, 1, +, and \* by monotonicity rules (e. $overline(( sans(. g . "," a <= b -> c <= d -> a ast c <= b ast d) ))$ and cancellation rules (e.g., c + $sans(a) <= sans(c) + sans(b) -> sans(a) <= sans(b)$

= 13.7 Summary of Newly Introduced Lean Constructs <summary-of-newly-introduced-lean-constructs>

*Notation*

coercion operator coe

*Tactics*

norm\_cast ring

normalizes coercions

normalizes ring expressions
