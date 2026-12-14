#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "2. Programs and Theorems", is-chapter: true)

We continue studying the basics of Lean, focusing on programs and theorems, but without carrying out any proofs yet. In particular, we review how to define new types and functions and how to state their intended properties as theorems.

= 2.1 Type Definitions <type-definitions>

A distinguishing feature of Lean’s calculus of inductive constructions is its built-in support for inductive types. An inductive type is a type whose values are built by applying special constants called constructors. Inductive types are a concise way of representing acyclic data in a program. You may know them under some other, largely synonymous names, including algebraic data types, inductive data types, freely generated data types, recursive data types, and data types.

= 2.1.1 Definition of Natural Numbers <definition-of-natural-numbers>

The “Hello, World!” example of inductive types is the type Nat (N) of natural numbers. In Lean, it can be defined as follows:

The first line announces to the world that we are introducing a new type called Nat, intended to represent the natural numbers. The second and third line declare two new constructors, Nat.zero : Nat and Nat.succ : Nat → Nat, that can be used to build values of type Nat. Following an established convention in computer science and logic, counting starts at zero. The second constructor is what makes this inductive definition interesting—it requires an argument of type Nat to produce a value of type Nat. The terms

Nat.zero Nat.succ Nat.zero Nat.succ (Nat.succ Nat.zero)

denote the different values of type Nat—zero, its successor, its successor’s successor, and so on. This notation is called unary—or Peano, after the logician Giuseppe Peano. For an alternative explanation of Peano numbers in Lean (and some amazing video game graphics), see Kevin Buzzard’s article “Can computers prove theorems?”1

The general format of type declarations is

```typescript
inductive type-name (params1 : type1) . . . (paramsk : typek) : Type
  where
  | constructor-name1 : constructor-type1

  | constructor-namen : constructor-typen
```

For the natural numbers, it is possible to tell Lean to use the familiar names 0, 1, 2, . . . , and indeed the predefined N type offers such syntactic sugar. But using the lengthier notations sheds more light on Lean’s type definitions.

In the Lean file accompanying this chapter, the definition of Nat is located in a namespace, delimited by namespace MyNat and end MyNat, to restrict its scope to a portion of the file. After end MyNat, any occurrence of Nat, Nat.zero, or Nat.succ will refer to Lean’s predefined type of natural numbers. Similarly, the entire file is put in the LoVe namespace to prevent name clashes with existing Lean libraries.

We can inspect an earlier definition at any point in Lean by using the \#print command. For example, \#print Nat within the MyNat namespace displays the following information:

```txt
inductive LoVe.MyNat.Nat : Type
number of parameters: 0
constructors:
LoVe.MyNat.Nat.zero : Nat
LoVe.MyNat.Nat.succ : Nat → Nat
```

The focus on natural numbers is one of the many features of this guide that reveal a bias towards computer science. Number theorists would be more interested in the integers Z and the rational numbers Q; analysts would want to work with the real numbers R and the complex numbers C. But the natural numbers are ubiquitous in computer science and enjoy a very simple definition as an inductive type. They can also be used to build other types, as we will see in Chapter 12.

= 2.1.2 Definition of Arithmetic Expressions <definition-of-arithmetic-expressions>

Our next example uses the integers. If we were to specify a calculator program or a programming language, we would likely need to define a type to represent arithmetic expressions as an abstract syntax tree. The example shows how this could be done in Lean:

```txt
inductive AExp : Type where
  | num : Z → AExp
  | var : String → AExp
  | add : AExp → AExp → AExp
  | sub : AExp → AExp → AExp
  | mul : AExp → AExp → AExp
  | div : AExp → AExp → AExp
```

1#link("http://chalkdustmagazine.com/features/can-computers-prove-theorems/")[http:\/\/chalkdustmagazine.com\/features\/can-computers-prove-theorems\/]

Mathematically, this definition is equivalent to defining the type AExp inductively by the following formation rules:

+ For every integer i, the term AExp.num i is an AExp value. (Intuitively, the constructor AExp.num “boxes” an integer into an arithmetic expression.)
+ For every character string $x _ ( r )$ the term AExp.var x is an AExp value.
+ If $sans(e) _ ( 1 )$ and $sans(e) _ ( 2 )$ are AExp values, then so are AExp.add $bold(e) _ ( 1 ) bold(e) _ ( 2 ) ,$ AExp.sub $bold(e) _ ( 1 ) bold(e) _ ( 2 ) ,$ AExp.mul $sans(e) _ ( 1 ) sans(e) _ ( 2 )$ , and AExp.div $sans(e) _ ( 1 ) sans(e) _ ( 2 )$

The above definition is exhaustive. The only possible values for AExp are those built using formation rules 1 to 3. Moreover, AExp values built using different formation rules are distinct. These two properties of inductive types are captured by the motto “No junk, no confusion” due to Joseph Goguen.

It may be instructive to compare the concise Lean specification of AExp above with a Java program that achieves the same. The program consists of one interface and six classes that implement $( sans(i) ) t ,$ corresponding to the AExp type and its six constructors:

```java
public interface AExp { }

public class Num implements AExp {
    public int num;

    public Num(int num) { this.num = num; }
}

public class Var implements AExp {
    public String var;

    public Var(String var) { this.var = var; }
}

public class Add implements AExp {
    public AExp left;
    public AExp right;

    public Add(AExp left, AExp right)
    { this.left = left; this.right = right; }
}

public class Sub implements AExp {
    public AExp left;
    public AExp right;

    public Sub(AExp left, AExp right)
    { this.left = left; this.right = right; }
}

public class Mul implements AExp {
    public AExp left;
```

```txt
     public AExp right;

    public Mul(AExp left, AExp right)
     { this.left = left; this.right = right; }
}

public class Div implements AExp {
    public AExp left;
    public AExp right;

    public Div(AExp left, AExp right)
     { this.left = left; this.right = right; }
}
```

In Python, the class declarations would be as follows:

```python
class AExp:
    pass

class Num(AExp):
    def __init__(self, num):
        self.num = num

class Var(AExp):
    def __init__(self, var):
        self.var = var

class Add(AExp):
    def __init__(self, left, right):
        self.left = left
        self.right = right

class Sub(AExp):
    def __init__(self, left, right):
        self.left = left
        self.right = right

class Mul(AExp):
    def __init__(self, left, right):
        self.left = left
        self.right = right

class Div(AExp):
    def __init__(self, left, right):
        self.left = left
        self.right = right
```

= 2.1.3 Definition of Lists <definition-of-lists>

The next type we consider is that of finite lists:

= 2.2. Function Definitions <function-definitions>

```txt
inductive List (α : Type) where
  | nil : List α
  | cons : α → List α → List α
```

The type is polymorphic: It is parameterized by a type α, which we can instantiate with concrete types. For example, List Z is the type of lists over integers, and List (List R) is the type of lists of lists of real numbers. The type constructor List takes a type as argument and returns a type. Like generics in Java and templates in C++, polymorphism is a mechanism that provides parameterized types.

The following commands display the constructors’ types:

```txt
#check List.nil
#check List.cons
```

Lean’s built-in lists offer syntactic sugar for writing lists:

$( [ ] ) & ( sans(f o r quad L i s t \_ n i l) ) \ ( sans(x : : x s) ) & ( sans(f o r quad L i s t \_ c o n s quad x quad x s) ) \ ( [ sans(x _ ( 1 ) "," dots.h "," quad x _ ( n )) ] ) & ( sans(f o r quad x _ ( 1 ) : : dots.h : : x _ ( n ) : : [ ]) )$

The :: operator, like all other binary operators, binds less tightly than function application. Thus, f x :: List.reverse ys is parsed as (f x) :: (List.reverse ys). It is good practice to avoid needless parentheses. They can quickly impair readability. In addition, it is important to put spaces around infix operators, to suggest the right precedence.

Functional programmers often use names such as xs, ys, zs for lists, although l is also common in Lean. A list contains many elements, so a plural form is natural. A list of cats might be called cats; a list of lists of cats, catss. When a nonempty list is presented as a head and a tail, we usually write, say, x :: xs or cat :: cats.

= 2.2 Function Definitions <function-definitions-1>

If all we want is to declare a function, we can use the opaque command (Section 1.2). But usually, we want to define the function’s behavior, and for this we can use the def command. Because Lean’s roots are in functional programming, functions are defined as mathematical expressions evaluating to a value, not as an imperative program modifying some state. Accordingly, recursion, rather than iteration with while or for, is the primary mechanism for traversing data.

= 2.2.1 Recursion on Natural Numbers <recursion-on-natural-numbers>

Let us see on a simple example how recursion works. The Lean definition of Fibonacci numbers is as follows:

```txt
def fib : N → N
 | 0    => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n
```

The patterns on the left correspond to the argument of the function. Here, fib is declared with a single argument of type N, so we pattern-match on a single natural number. A pattern is triggered when the input has the given form. For example, if the input is 1, then the pattern 1 matches it, and the corresponding right-hand side is evaluated. If the input is 5, then the pattern n + 2 is triggered, with n := 3. Then the right-hand side is evaluated with n set to 3, yielding fib 4 + fib 3.

The general format of recursive definitions is

```txt
def name (params1 : type1) . . . (paramsm : typem) : type
  | patterns1 => result1

  | patternsn => resultn
```

The parameters params1 to paramsm cannot be subjected to pattern matching, only the remaining arguments declared in type. If multiple patterns are provided on one line, they are separated by commas. Patterns may contain variables, which are then visible in the corresponding right-hand side, as well as constructors.

The basic arithmetic operations on natural numbers, such as addition, multi-plication, and exponentiation, can be defined by recursion. Of course, they are already defined in Lean (as +, \*, and ^), but they are useful exercises. We start with addition:

```txt
def add : N → N → N
  | m, Nat.zero => m
  | m, Nat.succ n => Nat.succ (add m n)
```

We pattern-match on two arguments at the same time, distinguishing the case where the second argument is zero and the case where it is nonzero. Each recursive call to add peels off one Nat.succ constructor from the second argument. Instead of Nat.zero and Nat.succ n, Lean also allows us to write 0 and n + 1 as syntactic sugar.

We can evaluate the result of applying add to numbers using \#eval or \#reduce:

```txt
#eval add 2 7
#reduce add 2 7
```

Both commands print 9 in Visual Studio Code. \#eval employs an optimized interpreter, whereas \#reduce uses Lean’s inference kernel, which is less efficient.

It is good practice to provide a few tests each time we define a function, to ensure that it behaves as expected. You can even leave the \#eval or \#reduce calls in your Lean files as documentation.

The definition of multiplication is similar to that of addition:

```txt
def mul : N → N → N
  | _, Nat.zero => Nat.zero
  | m, Nat.succ n => add m (mul m n)
```

The underscore (\_) stands for an unused variable. We could have put a name (e.g., m), but \_ documents our intentions better.

The \#eval command below prints 14, as expected:

```txt
#eval mul 2 7
```

Exponentiation (“m to the power of n”) can be defined in various ways. Our first proposal is structurally identical to the definition of multiplication:

= 2.2. Function Definitions <function-definitions-2>

```txt
def power : N → N → N
  | _, Nat.zero => 1
  | m, Nat.succ n => mul m (power m n)
```

We can factor out the first argument, m, and put it next to the function’s name, as a parameter, before the colon introducing the type of the function (excluding the parameter m):

```scala
def powerParam (m : N) : N → N
  | Nat.zero => 1
  | Nat.succ n => mul m (powerParam m n)
```

From the outside, there is no difference between the two definitions. In fact, we already saw this syntax for the type argument α of the List constructor (Section 2.1).

Yet another definition is possible by first introducing a general-purpose iterator and then using it with the right arguments:

```ocaml
def iter (α : Type) (z : α) (f : α → α) : N → α
  | Nat.zero => z
  | Nat.succ n => f (iter α z f n)
```

```txt
def powerIter (m n : N) : N :=
  iter N 1 (mul m) n
```

The iter function takes a type α, a “zero” value z, a unary function f, and a natural number n, and computes

$u n d e r b r a c e ( sans(f) ( sans(f) ( dots.c ( sans(f) z ) dots.c ) ) ) _ ( sans(n t i m e s) )$

It is an example of a higher-order function: a function that takes another function (here, f) as argument. In functional programming, functions are treated like any other objects and can be used as arguments or as the result of a function. Here, we use iter to compute m to the power of n as

$u n d e r b r a c e ( sans(m u l m) ( sans(m u l m) ( dots.c ( sans(m u l m 1) ) dots.c ) ) ) _ ( sans(n t i m e s) )$

Finally, notice that the definition of powerIter is not recursive. For nonrecursive functions without pattern matching, the syntax is simply

```txt
def name (params1 : type1) . . . (paramsm : typem) : type :=
  result
```

= 2.2.2 Recursion on Arithmetic Expressions <recursion-on-arithmetic-expressions>

Going back to the type of arithmetic expressions, if we wanted to implement an eval function in Java, we would probably add it as part of AExp’s interface and implement it in each subclass. For Add, Sub, Mul, and Div, we would recursively call eval on the left and right objects.

In Lean, the syntax is very compact. We define a single function and use pattern matching to distinguish the six cases:

```scala
def eval (env : String → Z) : AExp → Z
  | AExp.num i   => i
  | AExp.var x => env x
  | AExp.add e1 e2 => eval env e1 + eval env e2
  | AExp.sub e1 e2 => eval env e1 - eval env e2
  | AExp.mul e1 e2 => eval env e1 * eval env e2
  | AExp.div e1 e2 => eval env e1 / eval env e2
```

Notice that this function is higher-order: It takes a function, env, that represents an “environment” assigning values to the variables. The environment is used in the AExp.var case to evaluate a variable and is threaded through in the recursive cases (AExp.add, AExp.sub, AExp.mul, and AExp.div).

Perhaps you are worried about division by zero in the AExp.div case. Let us see what \#eval has to say about it, using some environment that assigns 7 to all variables:

```lisp
#eval eval (fun x → 7) (AExp.div (AExp.var "y") (AExp.num 0))
```

The output is 0. In Lean, division is conveniently defined as a total function that returns zero when the denominator is zero. For a lucid explanation of why this is not dangerous, see Buzzard’s blog.2

= 2.2.3 Recursion on Lists <recursion-on-lists>

Recursive functions on lists can be defined in a similar way:

```txt
def append (α : Type) : List α → List α → List α
  | List.nil,      ys => ys
  | List.cons x xs, ys => List.cons x (append α xs ys)
```

The append function takes three arguments: a type α and two lists of type List α.

```txt
#eval append N [3, 1] [4, 1, 5]
#eval append _ [3, 1] [4, 1, 5]
```

By passing the placeholder \_, we leave it to Lean to infer the type N from the type of the other two arguments.

To make the type argument α implicit, we can put it in curly braces { }:

```txt
def appendImplicit {α : Type} : List α → List α → List α
  | List.nil,      ys => ys
  | List.cons x xs, ys => List.cons x (appendImplicit xs ys)
```

```txt
#eval appendImplicit [3, 1] [4, 1, 5]
```

The at sign (\@) can be used to make the implicit arguments explicit. This is occasionally necessary to guide Lean’s parser.

```txt
#eval @appendImplicit N [3, 1] [4, 1, 5]
#eval @appendImplicit _ [3, 1] [4, 1, 5]
```

We can use syntactic sugar in the definition, both in the patterns on the lefthand sides of =\> and in the right-hand sides:

2#link("https://xenaproject.wordpress.com/2020/07/05/division-by-zero-in-type-theory-a-faq/")[https:\/\/xenaproject.wordpress.com\/2020\/07\/05\/division-by-zero-in-type-theory-afaq\/]

= 2.3. Theorem Statements <theorem-statements>

```txt
def appendPretty {α : Type} : List α → List α → List α
  | [],     ys => ys
  | x :: xs, ys => x :: appendPretty xs ys
```

In Lean’s standard library, the append function is an infix operator called ++. We can use it to define a function that reverses a list:

```txt
def reverse {α : Type} : List α → List α
  | []    => []
  | x :: xs => reverse xs ++ [x]
```

= 2.3 Theorem Statements <theorem-statements-1>

What makes Lean a proof assistant as well as a programming language is that we can state theorems about the types and constants we define and prove that they hold. In interactive theorem proving, the terms theorem, lemma, corollary, fact, property, and true statement are used more or less interchangeably. Similarly, propositions, logical formulas, and statements will all mean the same.

In Lean, propositions are simply terms of type Prop. This stands in contrast with first-order logic, where terms and formulas are traditionally distinguished in the syntax. A proposition that can be proved is called a theorem (or lemma, corollary, etc.); otherwise it is a nontheorem or false statement. Mathematicians sometimes use the term “proposition” as a synonym for theorem (e.g., “Proposition 3.14”), but in formal logic propositions can also be false.

Here are examples of true statements that can be made about the addition, multiplication, and list reversal operations defined in Section 2.2:

```verilog
theorem add_comm (m n : N) :
    add m n = add n m :=
  sorry

theorem add_assoc (l m n : N) :
    add (add l m) n = add l (add m n) :=
  sorry

theorem mul_comm (m n : N) :
    mul m n = mul n m :=
  sorry

theorem mul_assoc (l m n : N) :
    mul (mul l m) n = mul l (mul m n) :=
  sorry

theorem mul_add (l m n : N) :
    mul l (add m n) = add (mul l m) (mul l n) :=
  sorry

theorem reverse_reverse {α : Type} (xs : List α) :
    reverse (reverse xs) = xs :=
  sorry
```

The general format is

```txt
theorem name (params1 : type1) . . . (paramsm : typem) :
    statement :=
  proof
```

The := symbol separates the theorem’s statement and its proof. The syntax of theorem is very similar to that of a def command without pattern matching, with statement instead of type and proof instead of result. In the examples above, we put the marker sorry as a placeholder for the actual proof. The marker is quite literally an apology to future readers and to Lean for the absence of a proof. It is also a reason to worry, until we manage to eliminate it. In Chapters 3 and 4, we will see how to achieve this.

The intuitive semantic of a theorem command with a sorry proof is, “This proposition should be provable, but I have not carried out the proof yet—sorry.” Sometimes, we want to express a related idea, namely, “Let us assume this proposition holds.” Lean provides the axiom command for this, which is often used in conjunction with opaque. For example:

```yaml
opaque a : Z
opaque b : Z

axiom a_less_b :
   a < b
```

After the opaque commands, we have no information about a and b beyond their type. The axiom specifies a property they should have. The general format of the command is

```python
axiom name (params1 : type1) . . . (paramsm : typem) :
     statement
```

Axioms are dangerous, because they can lead to an inconsistent logic, in which we can derive False. For example, if we added a second axiom stating that a \> b, we could easily derive False. The history of interactive theorem proving is paved with inconsistent axioms. One anecdote among many: At the 2020 edition of the Certified Programs and Proofs conference, a submitted paper was rejected due to a flawed axiom, from which one of the peer reviewers derived False.3 Therefore, we will generally avoid axioms.

From Lean’s point of view, a theorem with a sorry proof is effectively an axiom and can be used to play havoc with the logic’s consistency. To prevent misunderstandings, it is better to use sorry only as a temporary measure, while developing a proof, and not as an alternative to the more explicit, and honest, axiom.

= 2.4 Summary of Newly Introduced Lean Constructs <summary-of-newly-introduced-lean-constructs>

= Diagnostic Commands <diagnostic-commands>

3One of the authors of that submission reported that the axiom has now been revised and derived as a theorem. The entire formal development is now axiom-free. The revised paper has been accepted at the conference Computer Aided Verification 2020 \[8\].

= 2.4. Summary of Newly Introduced Lean Constructs <summary-of-newly-introduced-lean-constructs-1>

\#eval executes a term using an optimized interpreter \#print prints the definition of a constant \#reduce executes a term using Lean’s inference kernel

= Declarations <declarations>

axiom states an axiom def defines a new constant inductive introduces a type and its constructors namespace . . . end collects declarations in a named scope theorem states a theorem and its proof

= Proof Command <proof-command>

sorry stands for a missing proof or definition
