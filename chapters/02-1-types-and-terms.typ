#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "1. Types and Terms", is-chapter: true)

We begin our journey by studying the basics of Lean, starting with terms (also called expressions) and their types.

Lean’s logical foundation is a rich logic called the calculus of inductive constructions, which supports dependent types. Lean’s logic is inspired by the λ- calculus and resembles typed functional programming languages such as Haskell, OCaml, and Standard ML. Even if you have not used any of these languages, you will recognize many of the concepts from modern languages (e.g., C++, Java, Python). In a first approximation:


$ sans(L e a n - f u n c t i o n a l ~ p r o g r a m m i n g) * sans(l o g i c) $


If your background is in mathematics, you probably already know most of the key concepts underlying functional programming, sometimes under different names. For example, the Haskell program


$ & mono(f i b) o d o t = o d o t \ & mono(f i b) mono(i) = mono(i) \ & mono(f i b) mono(n) = mono(f i b) (mono(n) - mono(2)) + mono(f i b) (mono(n) - mono(1)) $


closely matches the mathematical definition


$ ( h b a r b ( n ) = l e f t \{ ( ) & ( ( ) 0 ) & ( upright(i f ~) n = 0 ) \ ( ) & ( ( ) 1 ) & ( upright(i f ~) n = 1 ) \ ( ) & ( ( ) h b a r b ( n - 2 ) + h b a r b ( n - 1 ) ) & ( upright(i f ~) n >= 2 ) r i g h t . ) $


In this chapter, we restrict our attention to a fragment of Lean without dependent types, called simple type theory (or higher-order logic). This corresponds roughly to the simply typed λ-calculus \[3\] extended with an equality operator (=). It is an abstract, extremely simplified version of a programming language with a function-calling mechanism that prefigures functional programming.

= 1.1 Types <types>

Types can be basic types such as $ZZ , QQ ,$ and Bool or total functions $sigma -> tau ,$ where σ and τ are themselves types. Types indicate which values an expression may evaluate to. They introduce a discipline that is followed somewhat implicitly in mathematics. In principle, nothing prevents a mathematician from stating $bold(1) in 2$ but a typing discipline would mark this as the error it likely is.

Semantically, types can be viewed as sets. We would normally define the types $ZZ , QQ ,$ and Bool so that they faithfully capture the mathematicians’ Z and Q and the computer scientists’ Booleans, and similarly for the function arrow (→). But despite their similarities, Lean and mathematics are distinct languages. Lean’s types may be interpreted as sets, but they are not sets.

Higher-order types are types containing → arrows that are nested on the left of →, as in the type $( ZZ -> ZZ ) -> QQ$ . Values of such types are functions that take other functions as arguments. Accordingly, (Z → Z) → Q is the type of unary functions that take a function of type Z → Z as argument and that return a value of type Q.

= 1.2 Terms <terms>

The terms, or expressions, of simple type theory consist of

constants c;

variables x;

applications t u;

■anonymous functions fun x → t (also called λ-expressions).

Above, t and u denote arbitrary terms. We can also write t : σ to indicate that the term t has the type σ.

Let us review each kind of term:

A constant c : σ is a symbol of type σ whose meaning is fixed in the current global context. For example, an arithmetic theory might contain constants such as $circle.tiny : ZZ , mono(1) : ZZ ,$ abs : Z → N, square : N → N, and prime : N → Bool. Constants include functions (e.g., abs) and predicates (e.g., prime).

A variable x : σ is either bound or free. A bound variable refers back to the input x of an anonymous function fun x : σ t enclosing it. In contrast, a free variable is declared in the local context—a concept that will be explained below.

An application t u, where t : σ → τ and u : σ, is a term of type τ denoting the result of applying the function t to the argument u. For example, if t is abs and u is 0, then the application is abs 0. No parentheses are needed around the argument, unless it is a complex term—e.g., prime (abs 0).

Given a term t : τ, an anonymous function fun x : σ t denotes the total function of type σ → τ that maps each input value x of type σ to the body t, where x may occur in t. Thus, fun x : Z → square (abs x) denotes the function that maps (the value denoted by) 0 to (the value denoted by) square (abs 0), that maps 1 to square (abs 1), and so on. The variable x is said to be bound by fun. Accordingly, fun is called a binder. For mathematicians, a more familiar syntax would have been x square (abs x), without the fun keyword.

Constants and variables look syntactically similar, but they are considered different. Constants are declared globally, whereas variables are introduced locally by fun or some other binder.

Applications and anonymous functions mirror each other: An anonymous function “constructs” a function; an application “destructs” a function. What happens if we combine the two? If we apply an argument u of type σ to an anonymous function fun $sans(x) : sans(sigma) |-> sans(t) [ sans(x) ]$ , where t\[x\] represents some term that may contain x, then we obtain the term t\[u\]. (This is a slightly simplified view. Actually, if t\[x\] contains some binders, the bound variables might have to be renamed to avoid capturing u’s free variables. In Lean, this renaming takes place automatically.) Here are a few examples of applying an anonymous function:

$( sans(( f u n n : N |-> n ) sans(i)) ) & ( sans(y i e l d s quad t e x t l a n g l e ( t e x t e l l i p s i s )) ) \ ( sans(( f u n n : N |-> ( s q u a r e ) sans(( s q u a r e n )) ) sans(5)) ) & ( sans(y i e l d s quad ( s q u a r e ) sans(( s q u a r e sans(5) ))) ) \ ( sans(( f u n y : ( ZZ ) |-> mono(1) ) sans(0)) ) & ( sans(y i e l d s quad mono(1)) ) \ ( sans(( f u n x : ( ZZ ) |-> sans(( f u n y : ( ZZ ) |-> mono(x) )) ) sans(1)) ) & ( sans(y i e l d s quad ( f u n ) sans(y) : ( ZZ ) |-> mono(1)) )$

Although our functions are unary (i.e., they take one argument), we can build n-ary functions by nesting funs, using an ingenious technique called currying. For example, fun $sans(x) : sigma |-> ( sans(f u n) sans(y) : tau |-> sans(x) )$ denotes the function of type $sigma -> ( tau -> sigma )$ that takes two arguments and returns the first one. Strictly speaking, $sigma -> ( tau -> sigma )$ takes a single argument and returns a function, which in turn takes an argument.

Applications work in the same way: $sans(I f) sans(K) : = ( sans(f u n) sans(x) : ZZ |-> ( sans(f u n) sans(y) : ZZ |-> sans(x) ) )$ , then $upright(~ K ~ 1 ~) = ( upright(~ f u n ~ y ~) : upright(~ Z ~) |-> upright(~ 1 ~) )$ and $(K_1)_0 = 1$ . The function K in K 1, which is applied to a single argument, is said to be partially applied, because it can take an additional argument.

Currying is so useful a concept that we will omit most parentheses, writing

$( sigma -> tau -> upsilon quad sans(f o r quad) sigma -> ( tau -> upsilon ) ) \ ( ( sans(t u v) ) & ( sans(f o r quad ( t u ) v) ) \ ) \ ( sans(f u n) sans(x) c o l o n sigma |-> sans(f u n) sans(y) c o l o n tau |-> sans(t) quad sans(f o r quad) sans(f u n) sans(x) c o l o n sigma |-> ( sans(f u n) sans(y) c o l o n tau |-> sans(t) ) )$

We will also use these abbreviations:


$ ( sans(f u n) ( sans(x) : sigma ) ( sans(y) : tau ) |-> sans(t) quad sans(f o r quad f u n) sans(x) : sigma |-> sans(f u n) sans(y) : tau |-> sans(t) ) \ ( sans(f u n) sans(x) sans(y) : sigma |-> sans(t) quad sans(f o r quad f u n) ( sans(x) : sigma ) ( sans(y) : sigma ) |-> sans(t) ) $


Moreover, in an anonymous function fun $sans(x) : sigma |-> sans(t)$ , we can usually omit the type annotation : σ, writing


$ ( f u n ) ( x ) |-> ( t ) quad ( f o r quad f u n ) ( x ) : sigma |-> ( t ) $


Lean will then try to infer the type based on the body t and on the context surrounding the anonymous function. Type inference lightens notations and saves some keystrokes.

In mathematics, it is customary to write binary operators in infix syntax (e.g., $x + y$ . Such notations are also possible in Lean, as syntactic sugar for curried function application (e.g., add x y).

One way to work with Lean is to declare the types and constants we need using the opaque command. Consider the following declarations:

```txt
opaque a : Z
opaque b : Z
opaque f : Z → Z
opaque g : Z → Z → Z
```

```txt
#check fun x : Z → g (f (g a x)) (g x b)
#check fun x → g (f (g a x)) (g x b)
```

The first four lines declare four constants $( sans(a) , sans(b) , sans(f) , sans(g) ) ,$ , which can be used to form terms. The last two lines use the \#check command to type-check terms and show their types. Using traditional mathematical notations, the term on the last line would be written $x |-> g ( f _ ( ) ( g ( a , x ) ) , g ( x , b ) )$ . The \# prefix identifies diagnostic commands: commands that are useful for debugging but that we would not normally keep in our Lean files.

= 1.3 Type Checking and Type Inference <type-checking-and-type-inference>

When Lean parses a term, it checks whether the term is well typed. In the process, it tries to infer the types of bound variables if those are omitted—e.g., the type of x in fun x → square (square x).

For simple type theory, type checking and type inference are decidable problems. Advanced features such as overloading (the possibility to reuse the same name for several constants—e.g., 0 : N and 0 : R) can lead to undecidability \[25\]. Lean takes a pragmatic, computer-science-oriented approach and assumes that numerals $mono(0 "," 1 "," 2 "," dots)$ are of type N if several types are possible.

Lean’s type system can be expressed as a formal system. A formal system consists of judgments and of derivation rules for producing judgments. A typing judgment has the form $sans(C F t) : sigma$ and means that term t has type σ in local context C. For example, the judgment ⊢ abs : Z → N states that the constant abs has type Z → N in the empty local context.

The local context gives the types of the variables in t that are not bound by a fun. It is used to keep track of the variables bound by binders outside t. If the same variable x is bound multiple times, the last occurrence shadows the other ones. For example, the judgment $sans(x) : ZZ , sans(y) : NN , sans(y) : ZZ tack.r sans(y) : ZZ$ states that the variable y has type Z in the local context $sans(x) : ZZ , sans(y) : NN , sans(y) : ZZ .$

For simple type theory, the typing judgments are produced by four typing rules, one per kind of term:

$overline(( sans(( C r )) )) ( sans(C s r) ) \ ( sans(i f ~ c ~ i s ~ g l o b a l l y ~ d e c l a r e d ~ w i t h ~ t y p e ~ sigma) )$

$overline(( sans(( C l x : )) sigma )) ^ ( sans(( V A R )) ) sans(( i f x : )) sigma sans(( i s t h e r i g h t m o s t o c c u r r e n c e ( o f x i n c ) ))$


$ frac(sans(c h t) : sigma -> tau wide sans(c h t u) : sigma, sans(c h t u) : tau) sans(A P P) $



$ frac(upright(C)"," x: sigma tack.r upright(t): tau, upright(C) tack.r (upright(f r o m) x: sigma |-> upright(t)): sigma -> tau) upright(F M) $


Each rule has zero or more premises (above the horizontal bar), a conclusion (below the bar), and possibly a side condition (on the right). The premises are typing judgments, whereas the side conditions are arbitrary mathematical conditions on the mathematical variables occurring in the rule. To show the premises, we need to continue performing a derivation upward, as we will see in a moment. As for the side conditions, we can use the entire arsenal of mathematics to show that they are true.

The first two rules, labeled Cst and Var, have no premises, but they have side conditions that must be satisfied for the rules to apply. The last two rules take one or two judgments as premises and produce a new judgment. Fun is the only rule that modifies the local context: As we enter the body t of an anonymous function, we need to record the existence of the bound variable x and its type to be ready when we meet x in t.

We can use this rule system to prove that a given term is well typed by working our way backwards (i.e., upwards) and applying the rules, building a formal derivation of a typing judgment. Like natural trees, derivation trees are drawn with the root at the bottom. The derived judgment appears at the root, and each branch ends with the application of a premise-less rule. Rule applications are indicated by a horizontal bar and a label. The following typing derivation establishes that the term fun x : Z → abs x has type Z → N in an arbitrary local context C:


$ frac(sans(C) "," sans(x) : ZZ tack.r sans(a b s) : ZZ -> NN quad sans(C s) sans(T) quad overline(( sans(C) "," sans(x) : ZZ tack.r sans(x) : ZZ )) quad sans(A p p), underline(( sans(C) "," sans(x) : ZZ tack.r sans(a b s) sans(x) : NN )) quad sans(F u n)) $


Reading the proof from the root upwards, notice how the local context is threaded through and how it is extended by the Fun rule. The rule moves the variable bound by fun to the local context, making an application of Var possible further up the tree. If the variable x is already declared in C, it becomes shadowed by $sans(x) : ZZ$ after entering the fun expression.

In summary, the type system consists of derivation rules that can be (1) instantiated with arbitrary values for their mathematical variables and (2) connected to form derivation trees.

Here is a second example, this time starting with an empty local context:


$ frac(overline(( sans(x : ZZ "," y : ZZ : tack.r sans(x : ZZ)) )) sans(V A R), underline(( sans(x : ZZ tack.r ( sans(f u n) y : ZZ |-> sans(x) ) : ZZ -> ZZ) )) sans(F U N)) wide underline(( sans(F U N) )) wide $


Both examples so far were well typed. If we start with an ill-typed term, or if we specify the wrong type or context in the judgment at the root of the derivation tree, we will find that we cannot complete the derivation. A derivation constitutes a proof that a term is well typed and has the specified type in the given context.

The above type system checks only that terms are well typed. It does not check that types are well formed. For example, given the unary type constructor List, List Z (the type of lists of integers) is well formed, whereas Z List and List List are ill-formed. For simple type theory, well-formedness is easy to check: Only declared type constructors should be used, and each n-ary type constructor should be passed exactly n type arguments.

= 1.4 Type Inhabitation <type-inhabitation>

Given a type $sigma _ ( r )$ the type inhabitation problem consists of finding an “inhabitant” of that type—a term of type σ—within the empty local context. It may seem like a pointless exercise, but as we will see in Chapter $4 ,$ this problem is closely related to that of finding a proof of a proposition. Seemingly silly exercises of the form “find a term of type $sigma ^ ( ' ' )$ are good practice towards mastery of theorem proving.

Although this problem is in general undecidable, with the right strategy we can go a long way. To create a term of a given type, start with the placeholder \_ and recursively apply a combination of the following two steps:

+ If the type is of the form $sigma -> tau ,$ a possible inhabitant is an anonymous function, of the form fun $sans(x) : sigma |-> sans(Pi) _ ( - t )$ where \_ is a placeholder for a missing term of type τ. Lean will mark \_ as an error; if you hover over it in Visual Studio Code, a tooltip will show the missing term’s type as well as any variables declared in the local context.
+ Given a type σ (which may be a function type), you can use any constant c or variable x of type $tau _ ( 1 ) -> dots.c -> tau _ ( n ) -> sigma$ to build a term of type σ. For each argument, you need to put a placeholder, yielding $c dots.h dots.h o r x dots.h dots.h$

The placeholders can be eliminated recursively using the same strategy.

As an example, we will apply the strategy to find a term of type


$ ( alpha -> beta -> gamma ) -> ( ( beta -> alpha ) -> beta ) -> alpha -> gamma $


Initially, only step 1 is applicable, with


$ sigma : = alpha -> beta -> gamma quad sans(a n d) quad tau : = ( ( beta -> alpha ) -> beta ) -> alpha -> gamma $


(Recall that → is right-associative.) This results in the term fun $sans(f) |-> _ ( - sans(r) )$ which has the right type but has a placeholder left. Since the argument f has type $sigma _ ( r )$ a function type, it makes sense to use the name f for it. Then we continue recursively with the placeholder, of type τ. Again, only step 1 is possible, so we end up with the term fun f $frak( g ) |-> _ ( - ^ ( ' ) )$ where g has type $( beta -> alpha ) -> beta$ and the placeholder has type $alpha -> gamma .$ A third application of step 1 yields fun $( sans(f) ) ( sans(g) ) ( sans(a) ) |-> ( sans(Sigma) ) _ ( - )( sans(r) )$ where a has type α and the placeholder has type γ.

At this point, step 1 no longer applies. Let us see if step 2 is possible. The context surrounding the placeholder contains the following variables:


$ ( sans(f) ) : ( sans(alpha) ) -> ( sans(beta) ) -> ( sans(gamma) ) , ~ ( sans(g) ) : ( ( sans(beta) ) -> ( sans(alpha) ) ) -> ( sans(beta) ) , ~ ( sans(a) ) : ( sans(alpha) ) $


Recall that we are trying to build a term of type $gamma .$ The only variable we can use to achieve this is f: It takes two arguments and returns a value of type γ. So we replace the placeholder with the term $sans(f) _ ( - - e l l )$ where the two new placeholders stand for the two missing arguments. Putting everything together, we now have the term fun $sans(f g a) |-> sans(f) _ ( sans(--) )$

Following $bold(f) ^ ( ' ) bold(S)$ type, the placeholders are of type α and β, respectively. The first placeholder is easy to fill in, using step 2 again, by simply supplying a, of type $alpha _ ( r )$ with no arguments. For the second placeholder, we apply step 2 with the variable g, which is the only source of βs. Since $sans(g)$ takes an argument, we must supply a placeholder. This means our current term is fun $sans(f g a) |-> sans(f a) ( sans(g) _ ( - ) )$

We are almost done. The only placeholder left has type $beta -> alpha ,$ which is $bold(g) ^ ( ' ) bold(S)$ argument type. Applying step 1, we replace the placeholder with fun $( frak( b ) ) |-> ( frak( Omega ) ) _ ( - t )$ where \_ has type α. Here, we can simply supply a. Our final term is fun $sans(f g a) |-> sans(f a) ( sans(g))$ $( ( sans(f u n) ) ( sans(b) ) |-> ( sans(a) ) )$ .

The above derivation was tedious but deterministic: At each point, either step 1 or 2 was applicable, but not both. In general, this will not always be the case. For some other types, we might encounter dead ends and need to backtrack. We might also fail altogether, with nowhere to backtrack to.

The key idea is that the term should be syntactically correct at all times. The only red underlining we should see in Visual Studio Code should appear under the placeholders. In general, a good principle for software development is to start with a program that compiles, perform the smallest change possible to obtain a new compiling program, and repeat until the program is complete.

= 1.5 Summary of Newly Introduced Lean Constructs <summary-of-newly-introduced-lean-constructs>

At the end of this and most other chapters, we include a brief summary of the constructs introduced in the chapter. Some syntaxes have multiple meanings, which will be introduced gradually. We refer to The Lean 4 Manual \[1\], the Theorem Proving in Lean 4 \[13\] tutorial, and the mathlib documentation1for details.

= Diagnostic Command <diagnostic-command>

\#check checks and prints type of a term

= Declaration <declaration>

opaque declares an unspecified new constant or type

1#link("https://leanprover-community.github.io/mathlib4_docs/")[https:\/\/leanprover-community.github.io\/mathlib4\_docs\/]

```txt
inductive Nat : Type where
  | zero : Nat
  | succ : Nat → Nat
```
