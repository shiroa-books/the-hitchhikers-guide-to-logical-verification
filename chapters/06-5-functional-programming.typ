#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "5. Functional Programming", is-chapter: true)

We take a closer look at the essence of typed functional programming: inductive types, proofs by induction, recursive functions, pattern matching, structures (records), and type classes. The concepts covered here are described in more detail in Chapters 7 to 10 of Theorem Proving in Lean 4 \[13\].

= 5.1 Inductive Types <inductive-types>

Inductive types are modeled after the data types of typed functional programming languages (e.g., Haskell, ML, OCaml). They are also reminiscent of sealed classes in Scala. In Chapter 2, we saw some basic inductive types: the natural numbers, a type of arithmetic expressions, and the finite lists. In this chapter, we revisit the lists and study binary trees. We also take a brief look at vectors of length n, a dependent type.

Recall the definition of natural numbers as an inductive type:

```txt
inductive Nat : Type where
  | zero : Nat
  | succ : Nat → Nat
```

This defines the type Nat and the two constants Nat.zero and Nat.succ, called constructors. The definition also asserts some properties of the constructors. In addition, it introduces further constants that are used internally to support induction and recursion.

As we saw in Section 2.1, an inductive type is a type whose members are all the values that can be built by a finite number of applications of its constructors, and only those. Mottos:

No junk: The type contains no values beyond those expressible using the constructors.

No confusion: Values built using a different combination of constructors are different.

For natural numbers, “no junk” means that there are no special values (such as $- 1 , epsilon , infinity ,$ or NaN) that cannot be expressed using a finite combination of Nat.zero and Nat.succ, and “no confusion” ensures that Nat.zero ̸= Nat.succ n for all n and that Nat.succ is injective. In addition, values of inductive types are always

finite. The infinite term


$ ( N a t \_ s u c c ( N a t \_ s u c c ( N a t \_ s u c c ( N a t \_ s u c c dots.h ) ) ) ) $


is not a value. Nor does there exist a value n such that Nat.succ n = n, as we will show below.

Inductive types are very convenient to use, because they support induction and recursion and their constructors are well behaved, but not all types can be defined as an inductive type. In particular, mathematical types such as Q (the rationals) and R (the real numbers) require more elaborate constructions, based on quotienting and subtyping. This will be explained in Chapters 12 and $1 4$

= 5.2 Structural Induction <structural-induction>

Structural induction is a generalization of mathematical induction to arbitrary inductive types. To prove a goal n $: NN tack.r sans(P) [ sans(n) ]$ by structural induction on $sans(n) _ ( frak( r ) )$ it suffices to show two subgoals, traditionally called the base case and the induction step:


$ ( tack.r sans(P) [ circle.tiny ] ) \ ( sans(k) : sans(N) , sans(i h) : sans(P) [ sans(k) ] tack.r sans(P) [ sans(k) tack.l mono(i) ] ) $


We can of course also write Nat.zero and Nat.succ k instead of 0 and k + 1.

In general, the situation is more complex. The goal might contain some extra hypotheses (e.g., Q) that do not depend on n and others (e.g., R\[n\]) that do. Assuming we have one hypothesis of each kind, this gives the initial goal


$ ( h Q : Q , n : N , h R : R [ n ] tack.r S [ n ] ) $


Structural induction on n then produces the two subgoals


$ ( mono(h Q : Q "," h R : R [ o ] tack.r S [ o ]) ) \ ( mono(h Q : Q "," k : N "," i h : R [ k ] -> S [ k ] "," h R : R [ k + mono(i) ] tack.r S [ k + mono(i) ]) ) $


The hypothesis Q is simply carried over unchanged from the initial goal, whereas R\[n\] ⊢ S\[n\] is treated almost the same as if the goal’s target had been R\[n\] → S\[n\]. This is easy to check by taking $sans(P) [ sans(n) ] : = sans(R) [ sans(n) ] -> sans(S) [ sans(n) ]$ in the first example above. Since this general format is very verbose and hardly informative (now that we understand how it works), from now on we will present goals in the simplest form possible, without extra hypotheses.

For lists, given a goal xs : list $alpha tack.r sans(P) [ sans(x s) ]$ , structural induction on xs yields


$ sans(y) : alpha , sans(y s) : sans(l i s t) alpha , sans(i h) : sans(P) [ sans(y s) ] tack.r sans(P) [ sans(y) : : sans(y s) ] $


We can of course also write List.nil and List.cons y ys. There is no induction hypothesis associated with $y ,$ because y is not of list type.

For arithmetic expressions, the base cases are


$ mono(i : Z tack.r P [ A E x p . n u m i ]) $



$ sans(x) : mono(S t r i n g) tack.r sans(P) [ sans(A E x p) . sans(v a r) sans(x) ] $


= 5.2. Structural Induction <structural-induction-1>

and the induction steps are

$( ) & ( ( ) mono(e _ ( 1 )) mono(e _ ( 2 )) : mono(A E x p) , mono(i h _ ( 1 )) : mono(P [ e _ ( 1 ) ]) , mono(i h _ ( 2 )) : mono(P [ e _ ( 2 ) ]) tack.r mono(P [ A E x p \_ a d d e _ ( 1 ) e _ ( 2 ) ]) ) \ ( ) & ( ( ) mono(e _ ( 1 )) mono(e _ ( 2 )) : mono(A E x p) , mono(i h _ ( 1 )) : mono(P [ e _ ( 1 ) ]) , mono(i h _ ( 2 )) : mono(P [ e _ ( 2 ) ]) tack.r mono(P [ A E x p \_ s u b e _ ( 1 ) e _ ( 2 ) ]) ) \ ( ) & ( ( ) mono(e _ ( 1 )) mono(e _ ( 2 )) : mono(A E x p) , mono(i h _ ( 1 )) : mono(P [ e _ ( 1 ) ]) , mono(i h _ ( 2 )) : mono(P [ e _ ( 2 ) ]) tack.r mono(P [ A E x p \_ m u l e _ ( 1 ) e _ ( 2 ) ]) ) \ ( ) & ( ( ) mono(e _ ( 1 )) mono(e _ ( 2 )) : mono(A E x p) , mono(i h _ ( 1 )) : mono(P [ e _ ( 1 ) ]) , mono(i h _ ( 2 )) : mono(P [ e _ ( 2 ) ]) tack.r mono(P [ A E x p \_ d i v e _ ( 1 ) e _ ( 2 ) ]) )$

Notice the two induction hypotheses, about $bold(e _ ( 1 ))$ and $sans(e) _ ( 2 )$

In general, structural induction produces one subgoal per constructor. In each subgoal, induction hypotheses are available for all constructor arguments of the type we are performing the induction on.

Given an inductive type τ, the procedure to compute the subgoals is always the same:

+ Replace the hole in P\[ \] with each possible constructor applied to fresh variables (e.g., y :: ys), yielding as many subgoals as there are constructors.
+ Add these new variables (e.g., y, ys) to the local context.
+ Add induction hypotheses for all new variables of type τ.

As an example, we will prove that Nat.succ n ̸= n for all n : N. We start with an informal proof:

The proof is by structural induction on n.

Case 0: We must show Nat.succ 0 ̸= 0. This follows from the “no confusion” property of the constructors of inductive types.

Case Nat.succ k: The induction hypothesis is Nat.succ k ̸= k. We must show Nat.succ (Nat.succ k) ̸= Nat.succ k. By the injectivity of Nat.succ, we have that Nat.succ (Nat.succ k) = Nat.succ k is equivalent to Nat.succ k = k. Thus, it suffices to prove Nat.succ k ̸= k, which corresponds exactly to the induction hypothesis. ⊓⊔

Notice the main features of this informal proof, which you should aim to reproduce in your own informal arguments:

The proof starts with an unambiguous announcement of the type of proof we are carrying out (e.g., which kind of induction and on which variable).

The cases are clearly identified, and for each case, both the goal’s target and the hypotheses are stated.

The key theorems on which the proof relies are explicitly invoked (e.g., injectivity of Nat.succ).

Now let us carry out the proof in Lean:

```txt
theorem Nat.succ_neq_self (n : N) :
    Nat.succ n ̸= n :=
  by
    induction n with
    | zero       => simp
    | succ n’ ih =>
      intro hsucc
      apply ih
      apply Nat.succ.inj hsucc
```

The proof is somewhat artificial, because it could be replaced by a single simp invocation, but it is nonetheless illustrative.

= 5.3 Structural Recursion <structural-recursion>

Structural recursion is a form of recursion that allows us to peel off one constructor from the value on which we recurse. The factorial function below is structurally recursive:

```txt
def fact : N → N
  | 0   => 0
  | n + 1 => (n + 1) * fact n
```

The constructor we peel off here is Nat.succ (written + 1). Such functions are guaranteed to call themselves only finitely many times before the recursion stops; for example, fact 12345 will call itself 12345 times. The function is said to terminate. This property helps ensure logical consistency.

With structural recursion, there are as many equations as there are constructors. Novices are often tempted to supply additional, redundant cases, as in the following example:

```txt
def factThreeCases : N → N
  | 0   => 0
  | 1 => 1
  | n + 1 => (n + 1) * factThreeCases n
```

It is in your own best interest to resist this temptation. The more cases you have in your definitions, the more work it will be to reason about them. Keep in mind the saying that one good definition is worth three theorems.

For structurally recursive functions, Lean can automatically prove termination. For more general recursive schemes, the termination check may fail. Sometimes it does so for a good reason, as in the following example:

```txt
-- fails
def illegal : N → N
  | n => illegal n + 1
```

If Lean were to accept this definition, we could exploit it to prove that 0 = 1, by subtracting illegal n from each side of the equation illegal n = illegal n + 1. From 0 = 1, we could derive False, and from False, we could derive anything. Clearly, we do not want that.

If we had used opaque and axiom, nothing could have saved us:

```python
opaque immoral : N → N

axiom immoral_eq (n : N) :
    immoral n = immoral n + 1

theorem proof_of_False :
    False :=
  have hi : immoral 0 = immoral 0 + 1 :=
    immoral_eq 0
```

= 5.4. Pattern Matching Expressions <pattern-matching-expressions>

```txt
have him :
  immoral 0 - immoral 0 = immoral 0 + 1 - immoral 0 :=
  by rw [←hi]
have h0eq1 : 0 = 1 :=
  by simp at him
show False from
  by simp at h0eq1
```

Another reason for preferring def over opaque and axiom is that the defining equations can be used in computations. Tactics such as rfl that unify up to computation become stronger each time we introduce a definition, and the diagnostic commands \#eval and \#reduce can be used on defined constants.

The observant reader will have noticed that the above definitions of factorial are mathematically wrong: fact and factThreeCases shockingly return 0 regardless of the argument. We quite literally facted up. These embarrassing mistakes remind us to test our definitions and prove some of their properties. Although flawed axioms arise now and then, what is much more common are definitions that fail to capture the intended concepts. Just because a function is called fact does not mean that it actually computes factorials.

= 5.4 Pattern Matching Expressions <pattern-matching-expressions-1>

Pattern matching is possible not only at the top level of a def command but also deeply within terms, via a match expression. The construct has the following general syntax:

$( ( mono(m a t c h) quad t e r m mono(1) , quad dots , quad t e r m quad mono(w i t h) ) \ ( quad mid quad p a t t e r n mono(1) , quad dots , quad p a t t e r n mono(1) mono(1) mono(1) mono(1) mono(1) mono(1) mono(1) mono(1) mono(1) mono(1) mono(1) m a t h t t dots ))$

The construct is reminiscent of match in some modern programming languages. An English translation of the above match expression follows:

If they are respectively of the forms pattern11, . . ., pattern1m, then yield result1.

If they are respectively of the forms patternn1, . . ., patternnm, then yield resultn.

The patterns may contain variables, constructors, and nameless placeholders (\_). The resulti expressions may refer to the variables introduced in the corresponding patterns.

The following function definition demonstrates the syntax of pattern matching within expressions:

```txt
def bcount {α : Type} (p : α → Bool) : List α → N
 | []     => 0
```

```txt
| x :: xs =>
  match p x with
  | true => bcount p xs + 1
  | false => bcount p xs
```

The bcount function counts the number of elements in a list that satisfy the given predicate p. The predicate’s codomain is Bool. As a general rule, we will use type Bool, of Booleans, within programs and use the type Prop, of propositions, when stating properties of programs. The two values of type Bool are called false and true (in lowercase).1 The connectives are called or (infix: ||), and (infix: &&), and not (prefix: !).

The following diagram shows the interpretations of Bool and Prop:

#image("/images/inline-003.jpg", alt: "")

Dots represents elements, circles represents types, and the rectangle represents a type of types, or universe. We see that Bool is interpreted as a set with two values, whereas Prop consists of an infinite number of propositions (the types), each of which has zero or more proofs (the elements). We will refine this picture in Chapter 6.

We cannot match on a proposition (of type Prop), but we can use if–then– else instead. For example, the min operator on natural numbers operator can be defined as follows:

```txt
def min (a b : N) : N :=
  if a ≤ b then a else b
```

This requires a decidable (i.e., executable) proposition. This is the case for $<=$ Given concrete arguments such as 35 and 49, Lean can reduce $3 5 <= 4 9$ to True. Lean keeps track of decidability using a mechanism called type classes, which will be explained below.

= 5.5 Structures <structures>

Lean provides a convenient syntax for defining structures (also called records). These are essentially nonrecursive single-constructor inductive types with some syntactic sugar.

The definition below introduces a structure called RGB with three fields of type N called red, green, and blue:

```yaml
structure RGB where
  red : N
  green : N
  blue : N
```

1Lean also allows us to use True and False, but these are then implicitly converted from Prop to Bool. We generally recommend avoiding such implicit coercions. Unfortunately, there is no way to disable them.

= 5.5. Structures <structures-1>

This definition has roughly the same effect as the following commands:

```txt
inductive RGB : Type where
  | mk : N → N → N → RGB

def RGB.red : RGB → N
  | RGB.mk r _ _ => r

def RGB.green : RGB → N
  | RGB.mk _ g _ => g

def RGB.blue : RGB → N
  | RGB.mk _ _ b => b
```

We can define a new structure as the extension of an existing structure. The definition below extends RGB with a fourth field, called alpha:

```txt
structure RGBA extends RGB where
  alpha : N
```

The general syntax to define structures is

```txt
structure structure-name (params1 : type1) . . . (paramsk : typek)
   [extends structure1, ..., structurem] where
  field-name1 : field-type1

  field-namen : field-typen
```

The parameters params1, . . . , paramsk are effectively additional fields, but unlike field-name1, . . . , field-namen, they are stored in the type, as arguments to the type constructor (structure-name).

Values can be specified in a variety of syntaxes:

```txt
def pureRed : RGB :=
  RGB.mk 0xff 0x00 0x00

def pureGreen : RGB :=
  { red := 0x00
    green := 0xff
    blue := 0x00 }

def semitransparentGreen : RGBA :=
  { pureGreen with
    alpha := 0x7f }
```

The definition of semitransparentGreen copies all the values from pureGreen except for the alpha field, which it sets explicitly.

Next, we define an operation called shuffle:

```txt
def shuffle (c : RGB) : RGB :=
  { red := RGB.green c
    green := RGB.blue c
    blue := RGB.red c }
```

The definition relies on the generated selectors RGB.red, RGB.green, and RGB. blue. Instead of RGB.red c, we could also write c.red, and similarly for the other fields. Sometimes we will see this notation in Lean’s output, even if we do not use it ourselves.

Applying shuffle three times in a row is the same as not applying it at all:

```python
theorem shuffle_shuffle_shuffle (c : RGB) :
    shuffle (shuffle (shuffle c)) = c :=
  by rfl
```

= 5.6 Type Classes <type-classes>

Type classes are a mechanism that was popularized by Haskell and that is present in several proof assistants. In Lean, a type class is a structure type combining abstract constants and their properties.2 A type can be declared an instance of a type class by providing concrete definitions for the constants and proving that the properties hold. Based on the type, Lean retrieves the relevant instance.

A simple example is the type class Inhabited, which requires only a constant Inhabited.default and no properties:

```txt
class Inhabited (α : Type) : Type where
  default : α
```

The syntax is the same as for structures, except with the keyword class instead of structure. The parameter α represents an arbitrary type that could be a member of this class. This particular type class has a single parameter and a single field, but in general a type class can have multiple parameters and multiple fields.

Any type that has at least one element can be registered as an instance of the Inhabited type class. For example, we can register N by choosing an arbitrary number to be the default value:

```txt
instance Nat.Inhabited : Inhabited N :=
  { default := 0 }
```

This specifies a value called Nat.Inhabited of type Inhabited N. Because we use the keyword instance instead of def, the structure value is registered as the canonical instance to use whenever a structure of type Inhabited N is desired. In the global table storing type class instances, there is now an entry

```txt
Inhabited N  Nat.Inhabited
```

For lists, the empty list is an obvious default value that can be constructed even if α is not inhabited:

```txt
instance List.Inhabited {α : Type} : Inhabited (List α) :=
  { default := [] }
```

This adds the following entry to the global table:

```txt
Inhabited (List ?α)  List.Inhabited
```

2Despite its name, Lean’s type class mechanism is more closely related to Scala’s implicit arguments than to Haskell’s type classes.

As an example, observe that finite functions of type α → β can be represented by their function tables, of type $beta times dots.c times beta$ (with |α| copies of β). Accordingly, |α → β| = |β||α|. To make this 0, we must have both |β| = 0 and |α| ̸= 0. In other words, the type α → β is inhabited if either (1) β is inhabited or (2) α is not inhabited. We focus on case (1):

```txt
instance Fun.Inhabited {α β : Type} [Inhabited β] :
  Inhabited (α → β) :=
  { default := fun a : α → Inhabited.default }
```

The instance relies itself on an instance of the same type class but on a different type. This occurs frequently.

The type α × β of pairs, also called the product type, contains values of the form (a, b), where a : α and b : β. Given a pair ab : α × β, the first and second components can be extracted by writing Prod.fst ab and Prod.snd ab. To provide an inhabitant of α × β, we need both an inhabitant of α and an inhabitant of β:

```txt
instance Prod.Inhabited {α β : Type}
    [Inhabited α] [Inhabited β] :
  Inhabited (α × β) :=
  { default := (Inhabited.default, Inhabited.default) }
```

Using the Inhabited type class, we can define the head operation on lists: the function that returns the first element of a list. Because an empty list contains no elements, there is no meaningful value we can return in that case. Given a type that belongs to the Inhabited type class, we can simply return the default value:

```txt
def head {α : Type} [Inhabited α] : List α → α
  | [] => Inhabited.default
  | x :: _ => x
```

We require that α belongs to Inhabited by writing \[Inhabited α\]. This allows us to access Inhabited.default in the definition.

The syntax \[Inhabited α\] adds an implicit argument of the head constant. But unlike for other implicit arguments, Lean performs a type class search through all declared instances to determine the value of this argument. Thus, when running the command

```txt
#eval head ([] : List N)
```

Lean will look for an Inhabited N instance and find Nat.Inhabited, the instance we declared above. In that declaration, we set default to be 0 and hence this is what \#eval prints. If multiple instances are applicable and Lean chooses the wrong one, we can use the \@ syntax to transform type class arguments into explicit arguments and supply the desired type class instance.

Let us take a closer look at Inhabited.default:

```txt
Inhabited.default {α : Type} [Inhabited α] : α
```

Notice the use of square brackets \[ \]. When we used Inhabited.default α to define head, Lean looked for an instance of Inhabited α in the global table of registered instances and in the local context. The global table contained an entry for Inhabited N but none that matched Inhabited α. On the other hand, the local context contained an anonymous parameter of type Inhabited α, which could be used.

Lean’s core library defines List.head exactly as we did. In practice, almost all types are nonempty (with the notable exception of False), so the Inhabited restriction is hardly an issue.

We can prove abstract theorems about the Inhabited type class, such as

```txt
theorem head_head {α : Type} [Inhabited α] (xs : List α) :
    head [head xs] = head xs
```

The assumption \[Inhabited α\] is needed to use the operator head on lists of type List α. If we omit this assumption, Lean will raise an error telling us that type class synthesis failed.

There are more type classes with only a constant but no properties, including

```txt
class Zero (α : Type) where      class One (α : Type) where
  zero : α                         one : α

class Neg (α : Type) where       class Inv (α : Type) where
  neg : α → α                      inv : α → α

class Add (α : Type) where       class Mul (α : Type) where
  add : α → α → α                  mul : α → α → α
```

These syntactic type classes introduce constants that are used in different contexts with different semantics. For example, one can stand for the natural number 1, the integer 1, the real 1, the identity matrix, and many other concepts of oneness. The main purpose of these type classes is to form the foundation for a rich hierarchy of algebraic type classes (groups, monoids, rings, fields, etc.) and to allow the overloading of common mathematical symbols such as +, \*, 0, 1, and

Syntactic type classes do not impose severe restrictions on the types that can be declared instances. In contrast, the semantic type classes contain properties that restrict how the given constants behave.

In Section 3.6, we encountered the following semantic type classes:

```txt
class Std.Commutative (α : Type) (f : α → α → α) where
  comm : ∀a b, f a b = f b a
```

```txt
class Std.Associative (α : Type) (f : α → α → α) where
  assoc : ∀a b c, f (f a b) c = f a (f b c)
```

This time, the associations are not from a type to a constant, but from a type and a function to a property. Lean does not mind the abuse: Although they are called type classes, Lean’s type classes are very flexible and can be used to express all kinds of constraints.

Conceptually, Std.Commutative is a dependent type of triples (α, f, comm), and similarly for Std.Associative. The type of f depends on α, and the type of comm depends on α and f. Although they are parameters, α and f are also stored along with comm.

In Section 3.6, we registered our add function on N as a commutative and associative operation:

```txt
5.7. Lists
```

```txt
instance Associative_add : Std.Associative add :=
  { assoc := add_assoc }

instance Commutative_add : Std.Commutative add :=
  { comm := add_comm }
```

Whenever we try to access  N add, we obtain add\_comm, and similarly for  N add. The ac\_rfl tactic tries to look up the comm and assoc properties for all binary operators in the problem and exploits the properties whenever they are present.

The general syntax to define a type class is as follows:

```txt
class class-name (params1 : type1) . . . (paramsk : typek)
  extends structure₁, ..., structurem where
  constant-name1 : constant-type1

  constant-namen : constant-typen
  property-name1 : proposition1

  property-namep : propositionp
```

The general syntax to instantiate a type class is as follows:

```txt
instance instance-name : type-class arguments :=
  { constant1 := definition1,

    constantn := definitionn,
    property1 := proof1,

    propertyp := proofp }
```

= 5.7 Lists <lists>

Lean provides a rich library of functions on finite lists. In this section, we will review some of them, and we will define some of our own; these are good exercises to familiarize ourselves with functional programming in Lean.

In the first example, we perform a case distinction on a list:

```txt
theorem head_head_cases {α : Type} [Inhabited α]
      (xs : List α) :
    head [head xs] = head xs :=
  by
    cases xs with
    | nil       => rfl
    | cons x xs’ => rfl
```

The proof relies on cases, a relative of induction. It performs a case distinction on its argument but does not generate induction hypotheses. The invocation cases xs transforms a goal ⊢ P\[xs\] into two subgoals, ⊢ P\[\[\]\] and ⊢ P\[x :: xs’\]. We could also have used induction xs. If you find yourself hesitating between induction and cases, you can always choose induction and see afterwards if you needed the induction hypotheses—if you did not need it, it is good style to document that fact by replacing induction by cases.

In a structured proof, we can use match expressions to perform a case distinction:

```ocaml
theorem head_head_match {α : Type} [Inhabited α]
      (xs : List α) :
    head [head xs] = head xs :=
  match xs with
  | List.nil        => by rfl
  | List.cons x xs’ => by rfl
```

In the next example, we show how to exploit injectivity of constructors. The cases tactic uses injectivity to simplify equations in which both sides have the same constructor applied. In the proof below, the equation before simplification is x :: xs = y :: ys:

```txt
theorem injection_example {α : Type} (x y : α) (xs ys : List α)
      (h : x :: xs = y :: ys) :
    x = y ∧ xs = ys :=
  by
    cases h
    simp
```

The cases tactic replaces y by x and ys by xs throughout the goal, yielding the subgoal

$x = x and x s = x s$

which simp can easily prove.

The cases tactic is also useful when the constructors are different, to detect the impossible case:

```txt
theorem distinctness_example {α : Type} (y : α) (ys : List α)
      (h : [] = y :: ys) :
    False :=
  by cases h
```

Next, we define the map function on lists: a function that applies its argument f—which is itself a function—to all elements stored in a collection.

```rust
def map {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: map f xs
```

Notice that because f does not change in the recursive call, we put it in as a parameter of the entire definition. The alternative, which is the only option for arguments that change in recursive calls, would be as follows:

```txt
def mapArgs {α β : Type} : (α → β) → List α → List β
  | _, []    => []
  | f, x :: xs => f x :: mapArgs f xs
```

A basic property of map functions is that they have no effect if their argument is the identity function (fun x → x):

```txt
theorem map_ident {α : Type} (xs : List α) :
    map (fun x → x) xs = xs :=
  by
    induction xs with
    | nil          => rfl
    | cons x xs’ ih => simp [map, ih]
```

Another basic property is that successive maps can be compressed into a single map, whose argument is the composition of the functions involved:

```txt
theorem map_comp {α β γ : Type} (f : α → β) (g : β → γ)
      (xs : List α) :
    map g (map f xs) = map (fun x → g (f x)) xs :=
  by
    induction xs with
    | nil          => rfl
    | cons x xs’ ih => simp [map, ih]
```

When introducing new operations, it is useful to show how these behave when used in combination with other operations. An example follows:

```ocaml
theorem map_append {α β : Type} (f : α → β)
      (xs ys : List α) :
    map f (xs ++ ys) = map f xs ++ map f ys :=
  by
    induction xs with
    | nil          => rfl
    | cons x xs’ ih => simp [map, ih]
```

Remarkably, the last three proofs are textually identical. These are typical induction–rfl–simp proofs.

The next list operation removes the first element of a list, returning the tail:

```txt
def tail {α : Type} : List α → List α
  | [] => []
  | _ :: xs => xs
```

For \[\], we simply return \[\] as its own tail.

The counterpart of tail is a function that extracts the first element of a list. We already reviewed one solution in Section 5.6, using the Inhabited type class. Another possible definition uses an Option wrapper:

```txt
def headOpt {α : Type} : List α → Option α
  | [] => Option.none
  | x :: _ => Option.some x
```

The type Option α has two constructors: Option.none and Option.some a, where a : α. We use Option.none when we have no meaningful value to return and Option.some otherwise. We can think of Option.none as the null pointer of functional programming, but unlike null pointers (and null references), the type system guards against unsafe dereferences. To retrieve the value stored in an Option, we must pattern-match. Schematically:

```txt
match headOpt xs with
  | Option.none => handleTheError
  | Option.some x => doSomethingWithValue x
```

We cannot simply write doSomethingWithValue (headOpt xs), because this would be type-incorrect. The type system forces us to think about error handling.

Using the power of dependent types, we have another way to implement a partial function—namely, we can specify a precondition. The caller must then pass a proof that the precondition is satisfied as argument:

```txt
def headPre {α : Type} : (xs : List α) → xs ̸= [] → α
  | [], hxs => by simp at *
  | x :: _, hxs => x
```

The headPre function takes two explicit arguments. The first argument, xs, is a list. The second argument, hxs, is a proof of $sans(x s) != [ ]$ . Since the type xs ̸= \[\] of the second argument depends on the first argument, we must use the dependent type syntax (xs : List α) → rather than List α → so that we can name the first argument. The result of the function is a value of type α; thanks to the precondition, there is no need for an Option wrapper.

The second argument is used to rule out the case where xs is \[\]. In that case, the argument (called hxs) is a proof of $[ bold(Gamma) ] != [ bold(Gamma) ]$ , which is impossible. The proof derives a contradiction and exploits it to derive an arbitrary α. From a contradiction, we can derive anything, even an inhabitant of α.

We can then invoke the function as follows:

```asm
#eval headPre [3, 1, 4] (by simp)
```

This prints 3. The second argument, by simp, is a proof that \[3, 1, 4\] is not \[\].

Now, given two lists $[ x _ ( 1 ) , dots.h , x _ ( n ) ]$ and $[ y _ ( 1 ) , dots.h , y _ ( n ) ]$ of the same length, the zip operation constructs a list of pairs $[ ( x _ ( 1 ) , y _ ( 1 ) ) , dots.h , ( x _ ( n ) , y _ ( n ) ) ]$

```txt
def zip {α β : Type} : List α → List β → List (α × β)
 | x :: xs, y :: ys => (x, y) :: zip xs ys
  | [],          => []
 | _ :: _, []    => []
```

The function is also defined if one list is shorter than the other. For example, zip $[ upright(a), upright(b), upright(c) ] [ x, y ] = [ ( upright(a), x ), ( upright(b), y ) ]$ . Notice that the recursion, with three cases, deviates from the structural recursion schema.

The length of a list is defined by recursion:

```txt
def length {α : Type} : List α → N
  | []    => 0
  | x :: xs => length xs + 1
```

We can say something interesting about the length of zip’s result—namely, it is the minimum of the lengths of the two input lists:

```txt
theorem length_zip {α β : Type} (xs : List α) (ys : List β) :
    length (zip xs ys) = min (length xs) (length ys) :=
  by
    induction xs generalizing ys with
    | nil          => simp [zip, min, length]
    | cons x xs’ ih =>
      cases ys with
      | nil       => rfl
      | cons y ys’ => simp [zip, length, ih ys’, min_add_add]
```

The proof above teaches us yet another trick. The induction hypothesis is

```txt
ih : ∀ys : list β, length (zip xs ys) = min (length xs) (length ys)
```

Why is there a ∀ quantifier? The induction xs generalizing ys tactic generalized the theorem statement so that the induction hypothesis is not restricted to some fixed ys as the proof goal but can be used for arbitrary values of ys. Such flexibility is needed here because we want to instantiate the quantifier with ys’s tail (called ys’) and not with ys itself.

The proof relies on a theorem about the min function that we need to prove ourselves:

```txt
theorem min_add_add (l m n : N) :
    min (m + l) (n + l) = min m n + l :=
  by
    cases Classical.em (m ≤ n) with
    | inl h => simp [min, h]
    | inr h => simp [min, h]
```

Recall the definition min a b = (if a ≤ b then a else b). To reason about min, we often need to perform a case distinction on the condition a ≤ b. This is achieved using cases Classical.em (a ≤ b). This creates two subgoals: one with a ≤ b as a hypothesis and one with ¬ a ≤ b. The hypothesis is available in each case as h.

In a structured proof, there are two ways to perform a case distinction on a proposition:

```ocaml
theorem min_add_add_match (l m n : N) :
    min (m + l) (n + l) = min m n + l :=
  match Classical.em (m ≤ n) with
  | Or.inl h => by simp [min, h]
  | Or.inr h => by simp [min, h]

theorem min_add_add_if (l m n : N) :
    min (m + l) (n + l) = min m n + l :=
  if h : m ≤ n then
    by simp [min, h]
  else
    by simp [min, h]
```

We see again that the mechanisms that are available to write functional programs, such as match and if–then–else, are also available for writing structured proofs (which are, after all, terms). We can now add a few rows to the table pre-sented at the end of Section 4.7:

#table(
  columns: 3,
  [Tactical proof], [Structured proof], [Raw proof term], [cases t], [match t with], [match t with], [cases Classical.em Q], [if Q then ... else], [if Q then ... else]
)

We conclude with a distributivity law about map and zip, expressed using the Prod.fst and Prod.snd selectors on pairs:

```txt
theorem map_zip {α α’ β β’ : Type} (f : α → α’)
      (g : β → β’) :
    ∀xs ys,
      map (fun ab : α × β →
         (f (Prod.fst ab), g (Prod.snd ab)))
       (zip xs ys) =
      zip (map f xs) (map g ys)
  | x :: xs, y :: ys => by simp [zip, map, map_zip f g xs ys]
  | [],             => by rfl
 | _ :: _, []       => by rfl
```

The patterns on the left correspond exactly to the patterns used in the definition of zip. This is simpler than performing the induction on xs and the case distinction on ys separately, as we did when we proved length\_zip. Good proofs often follow the structure of the definitions they are based on.

In the definition of zip and in the proof of map\_zip, we were careful to specify three nonoverlapping patterns. It is also possible to write equations with overlapping patterns, as in

```txt
def f {α : Type} : List α → · · ·
  | [] => . . .
  | xs => . . . xs . . .
```

Since the patterns are applied sequentially, the above command defines the same function as

```txt
def f {α : Type} : List α → · · ·
  | []       => . . .
  | x :: xs => . . . (x :: xs) . . .
```

We generally recommend the latter, more explicit style, because it leads to fewer surprises.

= 5.8 Binary Trees <binary-trees>

Inductive types with constructors taking several recursive arguments define treelike objects. Binary trees have nodes with at most two children. Lean’s definition of binary trees follows:

```ocaml
inductive Tree (α : Type) : Type
  | nil : Tree α
  | node : α → Tree α → Tree α → Tree α
```

With binary trees, structural induction produces two induction hypotheses, one for each subtree of an inner node. To prove a goal t : Tree α ⊢ P\[t\] by structural induction on t, we need to show the subgoals

```txt
                                          ⊢ P[Tree.nil]
a : α, l r : Tree α, ih_l : P[l], ih_r : P[r] ⊢ P[Tree.node a l r]
```

The tree counterpart to list reversal is the mirror operation:

```txt
   (ih_l) mirror (mirror l) = l (ih_r) mirror (mirror r) = r
We must show mirror (mirror (Tree.node a l r)) = Tree.node a l r.
We have
  mirror (mirror (Tree.node a l r))
= mirror (Tree.node a (mirror r) (mirror l)) (by def. of mirror)
= Tree.node a (mirror (mirror l)) (mirror (mirror r)) (ditto)
= Tree.node a l (mirror (mirror r))                    (by ih_l)
= Tree.node a l r                                       (by ih_r)
                                                              ⊓⊔
```

= 5.8. Binary Trees <binary-trees-1>

```txt
def mirror {α : Type} : Tree α → Tree α
  | Tree.nil       => Tree.nil
  | Tree.node a l r => Tree.node a (mirror r) (mirror l)
```

Mirroring can be defined directly, without appealing to some append operation. As a result, reasoning about mirror is simpler than reasoning about reverse, as we can see below:

```txt
theorem mirror_mirror {α : Type} (t : Tree α) :
    mirror (mirror t) = t :=
  by
    induction t with
    | nil                  => rfl
    | node a l r ih_l ih_r => simp [mirror, ih_l, ih_r]
```

A more detailed informal proof is as follows:

The proof is by structural induction on t.

Case Tree.nil: We must show that mirror (mirror Tree.nil) = Tree.nil. This follows directly from the definition of mirror.

Case Tree.node a l r: The induction hypotheses are

To achieve the same level of detail in the Lean proof, we could use a calculational block (Section 4.4) instead of simp:

```ocaml
theorem mirror_mirror_calc {α : Type} :
    ∀t : Tree α, mirror (mirror t) = t
  | Tree.nil       => by rfl
  | Tree.node a l r =>
    calc
      mirror (mirror (Tree.node a l r))
      = mirror (Tree.node a (mirror r) (mirror l)) :=
        by rfl
       = Tree.node a (mirror (mirror l))
        (mirror (mirror r)) :=
        by rfl
       = Tree.node a l (mirror (mirror r)) :=
        by rw [mirror_mirror_calc l]
        = Tree.node a l r :=
        by rw [mirror_mirror_calc r]
```

We conclude with the following theorem, which will be useful in Chapter 6:

```txt
theorem mirror_Eq_nil_Iff {α : Type} :
    ∀t : Tree α, mirror t = Tree.nil ↔ t = Tree.nil
  | Tree.nil        => by simp [mirror]
  | Tree.node _ _ _ => by simp [mirror]
```

= 5.9 Cases Tactic <cases-tactic>

= cases <cases>

```txt
cases term -with
| constructor1 names1 => tactics1

I constructor names => tacticsn]
```

The cases tactic performs a case distinction on the specified term. This gives rise to as many subgoals as there are constructors in the definition of the term’s type. The tactic is similar to induction except that it does not produce induction hypotheses and it automatically excludes impossible cases. The optional names names1, . . . , namesn are used for any emerging variables or hypotheses.

```txt
cases hypothesis-of-the-form-l-equals-r
```

The cases tactic can also be used on a hypothesis h of the form l = r. It matches r against l and replaces all occurrences of the variables occurring in r with the corresponding terms in l everywhere in the goal. The remaining hypothesis l = l can be removed using clear h if desired.

```txt
cases Classical.em (proposition) with
| inl name-if-true => tactics-if-true
| inr name-if-false => tactics-if-false
```

The cases tactic can also be used to perform a case distinction on a proposition. Two cases emerge: one in which the proposition is true and one in which it is false. The optional names name-if-true and name-if-false are used for the hypothesis in the true and false cases, respectively.

= 5.10 Dependent Inductive Types <dependent-inductive-types>

The inductive types List α and Tree α fall within the simply typed fragment of Lean. Inductive types may also depend on (non-type) terms. A typical example is the type of lists of length n, or vectors:

```txt
inductive Vec (α : Type) : N → Type where
  | nil                               : Vec α 0
  | cons (a : α) {n : N} (v : Vec α n) : Vec α (n + 1)
```

Thus, the term Vec.cons 3 (Vec.cons 1 Vec.nil) has type Vec N 2. By encoding the vector length in the type, we can provide more precise information about the result of functions. A function such as Vec.reverse, which reverses a vector, would map a value Vec α n to another value of the same type, with the same n. And Vec.zip could require its two arguments to have the same length. Fixed-length vectors and matrices are useful in computer science and mathematics.

Unfortunately, this more precise information comes at a cost. Dependent inductive types cause difficulties when the terms they depend on are provably equal but not syntactically equal up to computation (e.g., m + n vs. n + m). In this guide, we will generally avoid dependent inductive types. They are briefly covered in this section for completeness. To put it unambiguously: This is not exam material.

The definitions below introduce conversions between lists and vectors:

```txt
def listOfVec {α : Type} : ∀{n : N}, Vec α n → List α
  | _, Vec.nil     => []
  | _, Vec.cons a v => a :: listOfVec v

def vecOfList {α : Type} :
    ∀xs : List α, Vec α (List.length xs)
  | [] => Vec.nil
  | x :: xs => Vec.cons x (vecOfList xs)
```

The listOfVec conversion takes a type α, a length n, and a vector of length n over α as arguments and returns a list over α. Although we do not care about the length n, it still needs to be an argument because it appears in the type of the third argument. We make the first two arguments, α and n, implicit since they can be inferred from the type of the third argument.

The vecOfList conversion takes a type α and a list over α as arguments and returns a vector of the same length as the list. Lean’s type checker is strong enough to determine that the two right-hand sides have the desired type.

By the PAT principle, proofs are analogous to function definitions. Let us verify that converting a vector to a list preserves its length:

```ocaml
theorem length_listOfVec {α : Type} :
   ∀(n : N) (v : Vec α n), List.length (listOfVec v) = n
  | _, Vec.nil   => by rfl
  | _, Vec.cons a v =>
    by simp [listOfVec, length_listOfVec _ v]
```

To prove a goal v : Vec α n ⊢ P\[v\] by structural induction on v, we might naively think that it suffices to show the following two subgoals:

```txt
                                 ⊢ P[Vec.nil]
m : N, a : α, u : Vec α m, ih : P[u] ⊢ P[Vec.cons a u]
```

This is naive because the subgoals are not even type-correct: The hole in P\[ \] has type Vec α n (the type of its original dweller, v), so we cannot simply plug Vec.nil, u, or Vec.cons a u—which have types Vec α 0, Vec α m, and Vec α (m + 1)—into that hole. We must massage P each time, replacing n with 0, m, or m + 1. Using the notation Pt\[ \] for the variant of P\[ \] where all occurrences of n are replaced by term t, we get

```python
                                  ⊢ P0[Vec.nil]
m : N, a : α, u : Vec α m, ih : Pm[u] ⊢ Pm+1[Vec.cons a u]
```

Proofs by case distinction using the cases tactic are similar, but without the induction hypothesis. Often, the length n will be not a variable but a complex term. Then the replacement of n in P\[ \] might not be intuitively meaningful. With cases, the corresponding subgoal is silently eliminated. Thus, a case distinction on a value of type Vec α 0 will yield only one subgoal, of the form ⊢ P\[Vec.nil\], since 0 could never be equal to a term of the form m + 1.

Dependently typed pattern matching is subtle, because the type of the value we match on may change according to the constructor. Given v : Vec α n, we might be tempted to write

```txt
match v with
| Vec.nil       => . . .
| Vec.cons a u => . . .
```

but this is just as naive as our first induction proof attempt above. Since the term n in the type Vec α n may change depending on the constructor, we must patternmatch on n as well:

```scala
match n, v with
| 0, Vec.nil           => . . .
| m + 1, Vec.cons a u => . . .
```

In essence, this is equivalent to

```txt
match n, v with
| 0, @Vec.nil α             => . . .
| m + 1, @Vec.cons α a m u => . . .
```

Often, it is sufficient to put placeholders in the first column:

```txt
match n, v with
| _, Vec.nil       => . . .
| _, Vec.cons a u => . . .
```

It may seem paradoxical to pattern-match on n only to ignore the result, but without it Lean cannot infer the second implicit argument of Vec.cons. In this respect, cases is more user-friendly than match.

= 5.11 Summary of Newly Introduced Lean Constructs <summary-of-newly-introduced-lean-constructs>

= Declarations <declarations>

```txt
class                declares a structure type as a type class
instance             declares a structure value as a type class instance
structure            introduces a structure type and its selectors
```

= Expressions <expressions>

if . . . then . . . else performs a case distinction on a decidable proposition match . . . with performs pattern matching

= Tactic <tactic>

cases performs a case distinction
