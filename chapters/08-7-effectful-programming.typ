#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "7. Effectful Programming", is-chapter: true)

Pure functional programming can sometimes feel overly restrictive. Effectful functional programming provides idioms that alleviate some of these restrictions, giving us the impression of programming with side effects, exceptions, nondeterminism, and other effects.

The underlying abstraction is called monad. Monads generalize programs with effects. They are popular in Haskell to write imperative programs. In Lean, they are used to express imperative programs and to reason about them. They are even useful for programming Lean itself, as we will see in Chapter 8.

These notes are inspired by Chapter 7 of Programming in Lean \[2\]. We also refer to Chapter 14 of Real World Haskell \[24\] for a general introduction to effectful functional programming.

= 7.1 Introductory Example <introductory-example>

Consider the following programming task:

Implement a function sum257 ns that sums up the second, fifth, and seventh items of a list ns of natural numbers. Use Option N for the result so that you can return Option.none if the list has too few items.

A straightforward solution would be as follows:

```txt
def nth {α : Type} : List α → Nat → Option α
  | [],           => Option.none
             _
  | x :: _, 0     => Option.some x
  | _ :: xs, n + 1 => nth xs n

def sum257 (ns : List N) : Option N :=
  match nth ns 1 with
  | Option.none => Option.none
  | Option.some n2 =>
    match nth ns 4 with
    | Option.none => Option.none
    | Option.some n5 =>
      match nth ns 6 with
      | Option.none => Option.none
      | Option.some n7 => Option.some (n2 + n5 + n7)
```

(Confusingly, nth counts elements from 0.) The code is quite inelegant, because of all the pattern matching on Option. Although the programming task is contrived, we can all recall writing code with nested error handling and ever increasing indentation levels.

We can do better, by concentrating the ugliness in one function:

```ocaml
def connect {α : Type} {β : Type} :
    Option α → (α → Option β) → Option β
  | Option.none, _ => Option.none
  | Option.some a, f => f a
```

The connect function works on an Option. If the value is Option.none, we leave it as is. This corresponds to an error condition, and errors are “sticky.” Otherwise, the value is of the form Option.some a, and we apply the operation f on a—or bind f’s argument to a. We can now use connect to program our sum function:

```txt
def sum257Connect (ns : List N) : Option N :=
  connect (nth ns 1)
    (fun n₂ → connect (nth ns 4)
       (fun n₅ → connect (nth ns 6)
          (fun n7 → Option.some (n₂ + n₅ + n7))))
```

Intuitively, the program performs the following steps:

+ Extract the second item from the list using nth. If there is no such item, nth returns Option.none; simply return this value. Otherwise, bind n2 to this item and continue with the next step.
+ Perform the same for the fifth and seventh item, mutatis mutandis.
+ Return the sum of n2, n5, and n7 in an Option.some wrapper.

Mathematically, our new function sum257Connect is equal to the original function sum257.

Instead of defining connect ourselves, we could have used Lean’s predefined general bind operation. It takes the same arguments in the same order. Here is the new code:

```lisp
def sum257Bind (ns : List N) : Option N :=
  bind (nth ns 1)
    (fun n₂ → bind (nth ns 4)
       (fun n₅ → bind (nth ns 6)
          (fun n7 → pure (n₂ + n₅ + n7))))
```

We also use the predefined pure function instead of Option.some to convert a pure α value to an Option α.

One of the advantages of using the predefined bind is that it provides syntactic sugar, in the form of the \>\>= operator:

```txt
def sum257Op (ns : List N) : Option N :=
  nth ns 1 >>=
    fun n₂ → nth ns 4 >>=
      fun n5 → nth ns 6 >>=
        fun n7 → pure (n₂ + n₅ + n7)
```

The syntax oa \>\>= f expands to bind oa f, where oa is of type Option α. The next-to-last version of the sum program uses heavier syntactic sugar:

```ocaml
def sum257Dos (ns : List N) : Option N :=
  do
    let n2 ← nth ns 1
    do
     let n5 ← nth ns 4
     do
       let n ← nth ns 6
       pure (n2 + n5 + n7)
```

The do notation provides a convenient syntax for effectful programs. The program do let a ← oa . . . is equivalent to oa $> > ( f u n a |-> dots )$ . If we are not interested in the result of oa’s computation, we can omit the let a ← binding and write do oa . . ., which expands to oa $p > = ( f u n \_ t -> dots )$

The do notation conveniently allows multiple let bindings in a single block. This brings us to the final version of the program:

```txt
def sum257Do (ns : List N) : Option N :=
  do
    let n2 ← nth ns 1
    let n5 ← nth ns 4
    let n7 ← nth ns 6
    pure (n2 + n5 + n7)
```

Each line with an arrow ← attempts to read a value. In case of failure, the entire program evaluates to Option.none.

The above function can be read as an imperative program where each of the nth calls can throw an exception. But even though the notation has an imperative flavor, the function is a pure functional program.

= 7.2 Two Operations and Three Laws <two-operations-and-three-laws>

The Option type constructor is an example of a monad, called the option monad. In general, a monad is a unary type constructor m : Type → Type equipped with two distinguished operations:

$( & ( ( sans(p u r e) ) \{ ( bold(alpha) ) : ( sans(T y p e) ) \} : ( bold(alpha) ) -> ( sans(m) ) ( bold(alpha) ) ) \ & ( ( sans(b i n d) ) \{ ( bold(alpha) ) ( bold(beta) ) : ( sans(T y p e) ) \} : ( sans(m) ) ( bold(alpha) ) -> ( ( bold(alpha) ) -> ( sans(m) ) ( bold(beta) ) ) -> ( sans(m) ) ( bold(beta) ) ) )$

As usual, curly braces denote implicit arguments. For options, the pure operation is simply Option.some, whereas bind amounts to our connect.

A value of type m α is an effectful program. The pure operation embeds a pure, effectless program of type α in m α. The bind operation composes two effectful programs, of types m α and m β. The first program’s output, of type α, is passed to the second program. The second program’s output is also the output of the composite program.

We can think of a monad as a box containing some data. The box captures some special effect (e.g., exceptions, a mutable state). The pure operation puts data into the box, whereas bind allows us to access the data in the box and modify it—possibly even changing its type, since the result has type m β, not m α. There is, however, no general way to extract the data from the box—i.e., to obtain an α from an m α. There might not be any α value in the box, or there might be several.

To summarize, pure a is a box containing the value a, with no effects, whereas bind ma f (also written ma \>\>= f or do a ← ma, f a) executes ma, then executes f with the unboxed result a of ma. It is convenient to use names such as ma or mb for boxed values of type m α or m β, and a or b for data of type α or β.

Monads are an abstract concept with many applications. The option type is only one instance among many. The following table gives an overview of some monad instances and their effects.

#table(
  columns: 2,
  [Type], [Effect], [id], [no effects], [Option], [simple exceptions], [fun α 7→ σ → α × σ], [threading through a state of type σ], [Set], [nondeterministic computations returning α values], [fun α 7→ t → α], [reading elements of type t (e.g., a configuration)], [fun α 7→ N × α], [adjoining running time (e.g., to model time complexity)], [fun α 7→ String × α], [adjoining text output (e.g., for logging)], [IO], [interaction with the operating system], [TacticM], [interaction with the proof assistant]
)

All of the above are unary type constructors m : Type → Type. Some effects can be combined (e.g., fun α → Option (t → α)). Some effects are not executable (e.g., Set); these are nonetheless useful for modeling programs abstractly. Specific type constructors m may provide further operators beyond pure and bind. For example, they may provide a way to extract the boxed value.

Monads have several benefits. They provide the highly readable do notation. They support generic operations, such as List.mmap {α β : Type} : (α → m β) → List α → m (List β), that work uniformly for all monads m. To quote Programming in Lean \[2\]:

The power of the abstraction is not only that it provides general functions and notation that can be used in all these various instantiations, but also that it provides a helpful way of thinking about what they all have in common.

Besides being a useful computer science concept, monads provide a nice example of axiomatic reasoning.

The bind and pure operations are normally required to obey three laws. The bind operation combines two programs. If either of these is a pure program, we can inline it and eliminate the bind. This gives us the first two laws:

and


$ & \ & sans(d) circle.tiny \ & quad sans(l)sans(e)sans(t)sans(a)^(') l e f t a r r o w s a n s (p)sans(u)sans(r)sans(e)sans(a) \ & quad sans(f)sans(a)^(') \ & quad = quad sans(f)sans(a)^(') \ & quad sans(d) circle.tiny \ & quad sans(l)sans(e)sans(t)sans(a) l e f t a r r o w s a n s (m)sans(a) \ & quad sans(p)sans(u)sans(r)sans(e)sans(a) $


The third law is an associativity rule for bind. It allows us to flatten a nested computation:

$( ( ( ( ( ( ( ( ( ( ( ( ( ( ( ( ( (a r r a y e n d ( dots )))))))))))))))))))$

Earlier we compared a monad to a box. It may help to think of the box more concretely as a Swiss bank account, with α := money. The first law means that if you put some money in the account, you can take it out. The second law means that nobody will notice if you take out some money and put it back afterwards. The third law means that performing two bank operations together followed by a third one is the same as performing the first one alone followed by the other two. Given the Swiss banks’ reputation for secrecy, all three laws seem plausible.

= 7.3 A Type Class <a-type-class>

Monads are a mathematical structure, so we use a type class to specify them in Lean. Recall that a type class is a structure type that is parameterized, typically by a type, but here by a type constructor m : Type → Type. Whenever we use a field from the type class on a concrete m, the type class inference mechanism retrieves the relevant structure value—the type class instance.

A possible Lean definition of monads, together with the three laws, follows:

```txt
class LawfulMonad (m : Type → Type)
  extends Pure m, Bind m where
  pure_bind {α β : Type} (a : α) (f : α → m β) :
    (pure a >>= f) = f a
  bind_pure {α : Type} (ma : m α) :
    (ma >>= pure) = ma
  bind_assoc {α β γ : Type} (f : α → m β) (g : β → m γ)
      (ma : m α) :
    ((ma >>= f) >>= g) = (ma >>= (fun a → f a >>= g))
```

Let us study this definition step by step:

We are creating a structure parameterized by a unary type constructor m—i.e., a value of type Type → Type.

The structure inherits the fields, and any syntactic sugar, from structures called Pure and Bind. These provide the pure and bind operations on m, with the expected types and the syntactic sugar.

Finally, three fields (pure\_bind, bind\_pure, and bind\_assoc) are added to those already provided by Pure and Bind. Each field is a proof of one of the three laws.

We call our type class LawfulMonad because the three laws are required to hold. To instantiate this definition, we must supply the type constructor m, suitable bind and pure operators, and proofs of the laws.

Lean includes its own concept of monads, also called LawfulMonad. It is roughly equivalent to our definition but is distributed over multiple type classes.

= 7.4 No Effects <no-effects>

In this section and in Sections 7.5 to 7.7, we will review various effects provided by specific monads. We start with the identity monad, which provides no special effects whatsoever.

Lean’s constant id {α : Type} : α → α is defined as the identity function fun x → x. The identity type constructor is obtained by taking α := Type. We can register it as a monad:

```verilog
def id.pure {α : Type} : α → id α
  | a => a

def id.bind {α β : Type} : id α → (α → id β) → id β
  | a, f => f a

instance id.LawfulMonad : LawfulMonad id :=
  { pure      := id.pure
    bind      := id.bind
    pure_bind :=
      by
        intro α β a f
       rfl
    bind_pure :=
      by
        intro α ma
       rfl
    bind_assoc :=
      by
       intro α β γ f g ma
        rfl }
```

The registration process requires us to provide five components: the pure and bind operations and the proofs of the three laws.

The identity monad is the simplest monad possible. It provides a simple box, with a single value in it, without any effect. It plays a similar role as 0 in additive arithmetic. We can think of the other monads as variations of it; for example, the option monad is an identity monad enriched with a special Option.none value representing an error state.

= 7.5 Basic Exceptions <basic-exceptions>

As we saw above, the option type provides a basic exception mechanism. The following code shows how to register Option : Type → Type as a lawful monad:

```txt
def Option.pure {α : Type} : α → Option α :=
  Option.some

def Option.bind {α β : Type} :
    Option α → (α → Option β) → Option β
  | Option.none, _ => Option.none
```

= 7.5. Basic Exceptions <basic-exceptions-1>

```txt
| Option.some a, f => f a
```

```txt
instance Option.LawfulMonad : LawfulMonad Option :=
  { pure      := Option.pure
    bind      := Option.bind
    pure_bind :=
      by
        intro α β a f
       rfl
    bind_pure :=
      by
        intro α ma
        cases ma with
        | none => rfl
        | some _ => rfl
    bind_assoc :=
      by
        intro α β γ f g ma
        cases ma with
        | none => rfl
        | some _ => rfl }
```

The three proofs are straightforward.

Beyond the standard operations, it can be useful to throw and catch exceptions. This can be implemented as follows:

```scala
def Option.throw {α : Type} : Option α :=
  Option.none

def Option.catch {α : Type} : Option α → Option α → Option α
  | Option.none, ma’ => ma’
  | Option.some a, _ => Option.some a
```

The Option.throw operation raises an exception, leaving the program in an error state (Option.none). The Option.catch operation can be used to recover from an earlier exception. If the program is currently in an error state, Option.catch invokes some exception-handling code (its second argument). This code might in turn raise a new exception. If Option.catch is applied to a normal state (of the form Option.some a), nothing happens.

As a convenient alternative to Option.catch ma ma’, Lean supports the syntax ma.catch ma’. Here is a schematic example that demonstrates throwing and catching with this syntax:

```txt
do
  if . . . then
    Option.throw
  else

.catch do
```

The corresponding Java code would look as follows:

```txt
try {
    if (. . .) {
        throw new UnknownException();
    } else {
    }
} catch (UnknownException e) {
}
```

Options cater for only one kind of error state. A more general abstraction, called error monad, supports different errors, as with the exceptions of Java and other programming languages.

= 7.6 Mutable State <mutable-state>

The state monad provides an abstraction corresponding to a mutable state. For some programming languages, the compiler can detect the use of the state monad and translate programs using them to more efficient imperative programs.

Admittedly, “abstraction corresponding to a mutable state” may sound somewhat abstract, so let us consider a semiconcrete example. If you have some experience with functional programming, you probably at some point or other have written code that looks very much like this fragment:

```txt
def welcomeNewUser (userName : String) (ctxt : Context) :
    (N × String) × Context :=
  let
    (userId, ctxt’) := createUser userName ctxt
    (password, ctxt’’) := generateTemporaryPassword userId ctxt’
    (ok, ctxt’’’) := sendUnencryptedEmail user password ctxt’’
  in
    ((userId, password), ctxt’’’)
```

(It is very important to send the password in an unencrypted email, and to ignore the ok status of the function.) The function takes some global state or context as input and invokes three functions in turn, each of which takes a context value and returns both some data and a new context. The context is effectively threaded through the program. This allows us to have a mutable state in a programming language without side effects.

The above approach is error-prone—it is all too easy to forget one prime (’) and pass the wrong context to a function. The code is also cluttered by all the context variables. What if we could simply write the following instead?

```txt
def welcomeNewUserDo (userName : String) :
    Context → (N × String) × Context :=
  do
    let user ← createUser userName
    let password ← generateTemporaryPassword user
```

```txt
let ok ← sendUnencryptedEmail user password
pure (user, password)
```

This is exactly what the state monad provides.

The state monad builds on top of a binary type constructor Action, which captures the concept of computations or actions over states of type σ with return values of type α. In Lean, Action σ α is defined as equal to σ → α × σ:1

```txt
def Action (σ α : Type) : Type :=
  σ → α × σ
```

(Since types are terms, we can use def also to define type abbreviations.) For a given type σ, we have that Action σ : Type → Type is a monad. The type σ abstracts over the exact memory layout. We could use tuples or lists to represent memory, for example, and instantiate the abstract state σ accordingly.

A stateful action is a function that takes some state and returns both a value and some new state. The σ → part of Action’s definition gives the old state; the left component of the cartesian product, α, gives the result of the computation; and the right component of the product, σ, gives the new state. Thus, the state is implicitly threaded through the program. As with other effectful programs, the do notation only exposes the data—the value of type α—and conceals the effect—the old and new σ states.

The case where σ := Unit, a type of cardinality one (similar to void in C or Java) whose unique value is written (), corresponds to the identity monad: The type Unit → α × Unit is isomorphic to α. This intuition can guide us when defining pure and bind.

We start by defining basic operations: two operations, read and write, to access the memory, and the standard operations bind and pure:

```txt
def Action.read {σ : Type} : Action σ σ
  | s => (s, s)

def Action.write {σ : Type} (s : σ) : Action σ Unit
  | _ => ((), s)

def Action.pure {σ α : Type} (a : α) : Action σ α
  | s => (a, s)

def Action.bind {σ : Type} {α β : Type} (ma : Action σ α)
      (f : α → Action σ β) :
    Action σ β
  | s =>
    match ma s with
    | (a, s’) => f a s’
```

The read operation simply returns the current state s (in the first pair component) and leaves the state unchanged (in the second pair component). The write operation replaces the current state with s and returns (). The pure operation returns the current state s unchanged tupled together with the given value a. The bind operation passes the initial state to the ma argument, yielding a result a and a new state s’. These are passed to f, which returns a new result and a new state.

1This type constructor is traditionally called State, but this name is very confusing.

To register the Action type constructor as a lawful monad, we need as before to prove the three laws:

```verilog
instance Action.LawfulMonad {σ : Type} :
  LawfulMonad (Action σ) :=
  { pure      := Action.pure
    bind      := Action.bind
    pure_bind :=
      by
        intro α β a f
       rfl
    bind_pure :=
     by
        intro α ma
       rfl
    bind_assoc :=
      by
        intro α β γ f g ma
       rfl }
```

As a concrete example, the following program removes all elements that are smaller than a previous element in the list, leaving us with a list of increasing elements. The maximal element is stored as the state σ. Notice how the state is accessed by read and write.

```txt
def increasingly : List N → Action N (List N)
  | []       => pure []
  | (n :: ns) =>
    do
      let prev ← Action.read
      if n < prev then
        increasingly ns
      else
       do
          Action.write n
          let ns’ ← increasingly ns
          pure (n :: ns’)
```

To execute the program, we must supply an initial state. The last state is returned along with the resulting list. It corresponds to the largest element encountered in the list or the start state. Thus, the commands

```txt
     #eval increasingly [1, 2, 3, 2] 0
     #eval increasingly [1, 2, 3, 2, 4, 5, 2] 0
produce the output
     ([1, 2, 3], 3)
     ([1, 2, 3, 4, 5], 5)
```

= 7.7 Nondeterminism <nondeterminism>

Whereas the option monad stores zero or one α values and the identity and state monads store exactly one value, the set monad stores a possibly infinite number of values. This is useful to model nondeterminism, as a set of possible behaviors.

Lean’s type Set α is defined as α → Prop. In other words, a set is identified with its characteristic predicate. Familiar operators such as the empty set (∅), the universal set (Set.univ), union (∪), intersection (∩), and membership (∈) are supported, as well as traditional curly brace notations such as {a}, {a, b}, and {x | P x}. Many set constructs can be simplified by simp.

The Set type constructor can be registered as a lawful monad as follows:

```txt
def Set.pure {α : Type} : α → Set α
  | a => {a}

def Set.bind {α β : Type} : Set α → (α → Set β) → Set β
  | A, f => {b | ∃a, a ∈ A ∧ b ∈ f a}

instance Set.LawfulMonad : LawfulMonad Set :=
  { pure      := Set.pure
    bind      := Set.bind
    pure_bind :=
      by
        intro α β a f
        simp [Set.pure, Set.bind]
    bind_pure :=
      by
        intro α ma
        simp [Set.pure, Set.bind]
    bind_assoc :=
      by
        intro α β γ f g ma
        simp [Set.bind]
        aesop }
```

The pure operation simply puts the given value a in a singleton set {a}. The bind operation calls f on all values in the set A and returns the union of all the results. For example, if A := {3, 8} and f := (fun a → {a + 1, a + 2}), then Set.bind A f equals{4, 5, 9, 10} .

Notice that, in all three proofs, we unfold the definitions of the generic pure and bind constants, followed by the definitions of Set.pure and Set.bind.

The last proof relies on the aesop tactic. The goal’s target is

$& ( forall mono(x) , \{ sans(b) mid exists sans(a) , ( exists sans(a) _ ( - ) mono(1) in sans(m a) , sans(a) in sans(f) sans(a) _ ( - ) mono(1) ) and sans(b) in sans(g) sans(a) \} ) \ & ( quad = \{ sans(b) mid exists sans(a) in sans(m a) , exists sans(a) _ ( - ) mono(1) in sans(f) sans(a) , sans(b) in sans(g) sans(a) _ ( - ) mono(1) \} )$

where the two sides of the equality are the same except for the placement of the existential quantifiers—and, confusingly, the names of the bound variables. This ugly proposition could be proved by a tedious sequence of introduction and elimination, but we deserve more automation.

An alternative to aesop above would be to invoke grind, a tactic inspired by so-called satisfiability modulo theories (SMT) solvers.

= 7.8 General-Purpose Tactics <general-purpose-tactics>

= aesop <aesop>

The aesop tactic \[19\], whose name stands for “automated extensible search for obvious proofs,” is a general-purpose proof search tactic. Among others, it performs elimination of the logical symbols ∧, ∨, ↔, and ∃ in hypotheses and introduction of ∧, ↔, and ∃ in the target, and it regularly invokes simp. It can succeed at proving a goal, fail, or succeed partially, leaving some unfinished subgoals to the user.

= grind <grind>

The grind tactic is inspired by modern SMT solvers. It uses a combination of reasoning engines working together to solve goals involving equality reasoning, case analysis, and linear arithmetic, among others. Unlike simp, grind reasons about equalities in an unoriented (i.e., not left-to-right) manner. It systematically derives new equalities from those present in the goal. For example, if the goal contains b = a and f b ̸= f a as hypotheses, grind will derive f b = f a from b = a and discover a contradiction with f b ̸= f a.

Some goals are solvable by grind and not by aesop and vice versa. It can be difficult to predict which tactic will be successful for a given goal.

= 7.9 A Generic Algorithm: Iteration over a List <a-generic-algorithm-iteration-over-a-list>

Suppose we apply an effectful function f on all elements of a list using map. We then obtain a regular list of effectful values. For example:

```txt
def nthsFine {α : Type} (xss : List (List α)) (n : N) :
    List (Option α) :=
  List.map (fun xs → nth xs n) xss
```

The function nthsFine xss n tries to extract the (n + 1)st element of each list in xss. Running

```txt
#eval nthsFine [[11, 12, 13, 14], [21, 22, 23]] 2
```

returns \[Option.some 13, Option.some 23\].

These Option.some constructors can be inconvenient. Often, we only care about whether any error arose. This leads us to our final example: a generic effectful program mmap that iterates over a list and applies an effectful function f to each element. The definition is recursive:

```txt
def mmap {m : Type → Type} [LawfulMonad m] {α β : Type}
     (f : α → m β) :
    List α → m (List β)
  | []    => pure []
  | a :: as =>
    do
     let b ← f a
```

7.10. Summary of Newly Introduced Lean Constructs

```txt
let bs ← mmap f as
pure (b :: bs)
```

Notice that the function returns a single m value containing a list and not a list of m values. Try to work out why it is well typed and has the desired behavior.

We can now trying using mmap instead of List.map:

```txt
     def nthsCoarse {α : Type} (xss : List (List α)) (n : N) :
         Option (List α) :=
      mmap (fun xs → nth xs n) xss
Running
    #eval nthsCoarse [[11, 12, 13, 14], [21, 22, 23]] 2
```

returns Option.some \[13, 23\], with a single Option.some around a pure list. The mmap function distributes over the append operator ++. The do notation is useful not only for defining functions but also for stating their properties:

```txt
theorem mmap_append {m : Type → Type} [LawfulMonad m]
      {α β : Type} (f : α → m β) :
    ∀as as’ : List α, mmap f (as ++ as’) =
      do
        let bs ← mmap f as
        let bs’ ← mmap f as’
        pure (bs ++ bs’)
  | [],         =>
    by simp [mmap, LawfulMonad.bind_pure, LawfulMonad.pure_bind]
  | a :: as, as’ =>
    by simp [mmap, mmap_append _ as as’, LawfulMonad.pure_bind,
      LawfulMonad.bind_assoc]
```

= 7.10 Summary of Newly Introduced Lean Constructs <summary-of-newly-introduced-lean-constructs>

= Notations <notations>

```txt
do                    indicates the start of an effectful program
let . . . ← . .       assigns a variable in an effectful program
>>=                   composes effectful computations
```

= Theorem <theorem>

```txt
Set.ext             set extensionality
```

= Tactics <tactics>

```txt
aesop               proves propositions using a generic search procedure
grind               proves propositions using SMT-style reasoning
```
