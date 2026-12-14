#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "14. Rational and Real Numbers", is-chapter: true)

In previous chapters, we have seen how the natural numbers N can be defined as an inductive type and how the integers Z can be defined as a quotient over N × N. In this chapter, we review the construction of the rational numbers Q and the real numbers R. The tools used for these constructions are inductive types, subtypes, and quotients.

The following procedure can be used to construct types that enjoy specific properties:

+ Create a new type that is large enough to represent all elements, but not necessarily in a unique manner.
+ Take the quotient of this representation, equating elements as needed.
+ Define operators on the quotient type by lifting functions from the base type, and prove that they are compatible with the quotient relation.

We used this approach to construct the type Z in Section 12.5.1. It can also be used for Q and R.

= 14.1 Rational Numbers <rational-numbers>

A rational number is a number that can be expressed as a fraction n\/d of integers n and d, where d ̸= 0:

```txt
structure Fraction where
  num          : Z
  denom        : Z
  denom_Neq_zero : denom ̸= 0
```

The number n is called the numerator, and the number d is called the denominator. The representation of a rational number as a fraction is not unique. For example, the rationals $1 / 2 , 2 / 4 _ ( 1 )$ and −1\/−2 are all equal. This representation as a fraction will serve as the base type of which we will take the quotient.

Two fractions $n _ ( 1 ) / d _ ( 1 )$ and $n _ ( 2 ) / d _ ( 2 )$ represent the same rational number if the ratio between numerator and denominator are the same: $n_(1) * d_(2) = n_(2) * d_(1)$ . To construct the quotient over the type Fraction with respect to this relation, we show that the relation is an equivalence relation. This is achieved by declaring Fraction an instance of the Setoid type class:

namespace Fraction

```txt
instance Setoid : Setoid Fraction :=
  { r :=
      fun a b : Fraction  num a * denom b = num b * denom a
    iseqv :=
      { refl := by aesop
        symm := by aesop
        trans :=
         by
           intro a b c heq_ab heq_bc
           apply Int.eq_of_mul_eq_mul_right (denom_Neq_zero b)
           calc
             num a * denom c * denom b
             = num a * denom b * denom c :=
               by ac_rfl
               = num b * denom a * denom c :=
               by rw [heq_ab]
               = num b * denom c * denom a :=
               by ac_rfl
               = num c * denom b * denom a :=
               by rw [heq_bc]
               = num c * denom a * denom b :=
               by ac_rfl } }
```

```txt
theorem Setoid_Iff (a b : Fraction) :
    a ≈ b ↔ num a * denom b = num b * denom a :=
  by rfl
```

```txt
end Fraction
```

Then we can define the type of rationals as the quotient over this setoid:

```ocaml
def Rat : Type :=
  Quotient Fraction.Setoid
```

To define zero, one, addition, multiplication, and other operations, we first define them on the Fraction type. To add two fractions, we convert them to a common denominator and add the numerators. The easiest common denominator to use is simply the product of the two denominators:

namespace Fraction

```txt
instance Add : Add Fraction :=
  { add := fun a b : Fraction →
     { num            := num a * denom b + num b * denom a
        denom         := denom a * denom b
        denom_Neq_zero := by simp [denom_Neq_zero] } }
```

We register these operations as instances of the syntactic type classes such as Add to be able to use convenient notation such as + on Fraction. Similarly, we define zero as 0 := 0\/1, one as 1 := 1\/1, and multiplication as the pairwise multiplication of numerators and denominators.

To lift these operations to the type of rational numbers, Rat, we must prove them compatible with ≈:

= 14.1. Rational Numbers <rational-numbers-1>

```txt
@[simp] theorem add_num (a b : Fraction) :
    num (a + b) = num a * denom b + num b * denom a :=
  by rfl

@[simp] theorem add_denom (a b : Fraction) :
    denom (a + b) = denom a * denom b :=
  by rfl

theorem Setoid_add {a a’ b b’ : Fraction} (ha : a ≈ a’)
      (hb : b ≈ b’) :
    a + b ≈ a’ + b’ :=
  by
    simp [Setoid_Iff, add_denom, add_num] at *
    calc
      (num a * denom b + num b * denom a)
          * (denom a’ * denom b’)
      = num a * denom a’ * denom b * denom b’
        + num b * denom b’ * denom a * denom a’ :=
        by grind
       = num a’ * denom a * denom b * denom b’
            + num b’ * denom b * denom a * denom a’ :=
        by simp [*]
       = (num a’ * denom b’ + num b’ * denom a’)
            * (denom a * denom b) :=
        by grind
```

end Fraction

Then we can use Quotient.lift(2) to define the Rat operations, and we can instantiate the relevant syntactic type classes, such as

```txt
namespace Rat

instance Add : Add Rat :=
  { add := Quotient.lift₂ (fun a b : Fraction → mk (a + b))
      (by
         intro a b a’ b’ ha hb
         apply Quotient.sound
         exact Fraction.Setoid_add ha hb) }
```

end Rat

From here, we can proceed and prove all the properties needed to make Rat an instance of Field.

*Alternative Definitions of the Rational Numbers* In mathlib, another approach is used to define the rationals. The type Rat is defined as a subtype of Fraction, with the requirement that the denominator is positive and that the numerator and the denominator are coprime (i.e., they have no common divisors except 1 and −1):

```scala
def Rat.IsCanonical (a : Fraction) : Prop :=
  Fraction.denom a > 0
  ∧ Nat.Coprime (Int.natAbs (Fraction.num a))
      (Int.natAbs (Fraction.denom a))

def Rat : Type :=
  {a : Fraction // Rat.IsCanonical a}
```

This is an instance of the general strategy described in Section 12.5.3. With this approach, no quotient is required, computation is more efficient, and more properties are syntactic equalities up to computation. A drawback is that function definitions become more complicated due to the need to normalize fractions.

= 14.2 Real Numbers <real-numbers>

Some sequences of rational numbers seem to converge because the numbers in the sequence get closer and closer to each other and yet do not converge to a rational number. The sequence


$ a_(0) & = 1 \ a_(1) & = 1.4 \ a_(2) & = 1.41 \ a_(3) & = 1.414 \ a_(4) & = 1.4142 \ & v d o t s $


where $a _ ( n )$ is the largest number with n digits after the decimal point such that $a _ ( eta ) ^ ( 2 ) < 2 ,$ is such a sequence. It seems to converge because each $a _ ( n )$ is at most $1 0 ^ ( - n )$ away from any of the following numbers, but the limit is $( sqrt(2) ) in.not QQ .$ . In that sense, the rational numbers are incomplete, and the reals are their completion. To construct the reals, we need to fill in the gaps that are revealed by these sequences that seem to converge but do not.

Cauchy sequences capture the notion of a sequence that seems to converge. A sequence $a _ ( 0 ) , a _ ( 1 ) , dots.h$ is Cauchy if for any $epsilon > 0 ,$ there exists an $N in NN$ such that for all $m >= N ,$ we have $| a _ ( N ) - a _ ( m ) | < epsilon$ . In other words, no matter how small we choose $epsilon _ ( r )$ we can always find a point in the sequence from which all following numbers deviate by less than ε.

We formalize sequences of rational numbers as functions $sans(f) : NN -> QQ$ and denote the absolute value | | by abs. This yields the following Lean definition of Cauchy sequences:

```txt
def IsCauchySeq (f : N → Q) : Prop :=
  ∀ε > 0, ∃N, ∀m ≥ N, abs (f N - f m) < ε
```

Not every sequence is a Cauchy sequence:

```txt
theorem id_Not_CauchySeq :
    ¬ IsCauchySeq (fun n : N → (n : Q)) :=
  by
    rw [IsCauchySeq]
```

= 14.2. Real Numbers <real-numbers-1>

```txt
intro h
cases h 1 zero_lt_one with
| intro i hi =>
  have hi_succi :=
    hi (i + 1) (by simp)
  simp at hi_succi
```

We define a type of Cauchy sequences as a subtype:

```txt
def CauchySeq : Type :=
  {f : N → Q // IsCauchySeq f}
```

It will be convenient to have an auxiliary function that extracts the actual sequence from a CauchySeq:

```txt
def seqOf (f : CauchySeq) : N → Q :=
  Subtype.val f
```

The basic idea of the construction is to represent the real numbers by Cauchy sequences. Each Cauchy sequence represents the real number that is its limit; for example, the sequence $a _ ( n ) = 1 / n$ represents the real number 0, and the sequence 1, 1.4, 1.41, . . . represents the real number $sqrt(2) .$

Two different Cauchy sequences can represent the same real number; for example, the sequence $a _ ( n ) = 1 / n$ and the constant sequence $b _ ( n ) = 0$ both represent 0. Therefore, we need to take the quotient over sequences representing the same real number. Two sequences represent the same real number when their difference converges to zero:

namespace CauchySeq

```txt
instance Setoid : Setoid CauchySeq :=
{ r :=
    fun f g : CauchySeq →
      ∀ε > 0, ∃N, ∀m ≥ N, abs (seqOf f m - seqOf g m) < ε
  iseqv :=
    { refl :=
        by
          intro f ε hε
          apply Exists.intro 0
          aesop
      symm :=
        by
          intro f g hfg ε hε
          cases hfg ε hε with
          | intro N hN =>
            apply Exists.intro N
            intro m hm
            rw [abs_sub_comm]
            apply hN m hm
      trans :=
        by
          intro f g h hfg hgh ε hε
```

```txt
namespace Real
```

```txt
cases hfg (ε / 2) (by linarith) with
| intro N1 hN1 =>
  cases hgh (ε / 2) (by linarith) with
  | intro N2 hN2 =>
    apply Exists.intro (max N1 N2)
    intro m hm
    calc
      abs (seqOf f m - seqOf h m)
      ≤ abs (seqOf f m - seqOf g m)
        + abs (seqOf g m - seqOf h m) :=
        by apply abs_sub_le
      < ε / 2 + ε / 2 :=
      add_lt_add (hN1 m (le_of_max_le_left hm))
        (hN2 m (le_of_max_le_right hm))
      = ε :=
      by simp } }
```

```txt
theorem Setoid_iff (f g : CauchySeq) :
    f ≈ g ↔
   ∀ε > 0, ∃N, ∀m ≥ N, abs (seqOf f m - seqOf g m) < ε :=
  by rfl
```

```txt
end CauchySeq
```

Using this Setoid instance, we can now define the real numbers:

```scala
def Real : Type :=
  Quotient CauchySeq.Setoid
```

As with the rational numbers, we need to define zero, one, addition, multiplication, and other operators. We define them on CauchySeq first and lift them to Real afterwards. For the constants 0 and 1, we can define them simply as constant sequences. Any constant sequence is a Cauchy sequence:

namespace CauchySeq

```ocaml
def const (q : Q) : CauchySeq :=
  Subtype.mk (fun _ : N ↔ q)
    (by
       rw [IsCauchySeq]
       intro ε hε
       aesop)
```

```txt
end CauchySeq
```

We can declare Real instances of the syntactic type classes Zero and One:

```txt
instance Zero : Zero Real :=
  { zero := [CauchySeq.const o }

instance One : One Real :=
  { one := [CauchySeq.const 1}
```

= 14.2. Real Numbers <real-numbers-2>

end Real

Defining addition of real numbers requires a little more effort. We define addition on Cauchy sequences by adding the elements of the sequence pairwise:

```txt
namespace CauchySeq
instance Add : Add CauchySeq :=
  { add := fun f g : CauchySeq →
      Subtype.mk (fun n : N ↔ seqOf f n + seqOf g n) sorry }
```

This definition requires a proof that the result is a Cauchy sequence, given that f and g are Cauchy sequences. It is lengthy and replaced by sorry above. Next, we need to show that this addition is compatible with ≈:

```txt
theorem Setoid_add {f f’ g g’ : CauchySeq} (hf : f ≈ f’)
      (hg : g ≈ g’) :
    f + g ≈ f’ + g’ :=
  by
    intro ε0 hε0
    simp
    cases hf (ε0 / 2) (by linarith) with
    | intro Nf hNf =>
      cases hg (ε0 / 2) (by linarith) with
      | intro Ng hNg =>
        apply Exists.intro (max Nf Ng)
        intro m hm
        calc
          abs (seqOf (f + g) m - seqOf (f’ + g’) m)
          = abs ((seqOf f m + seqOf g m)
            - (seqOf f’ m + seqOf g’ m)) :=
            by rfl
           = abs ((seqOf f m - seqOf f’ m)
              + (seqOf g m - seqOf g’ m)) :=
            by
              have arg_eq :
                seqOf f m + seqOf g m
                  - (seqOf f’ m + seqOf g’ m) =
                seqOf f m - seqOf f’ m
                  + (seqOf g m - seqOf g’ m) :=
                by linarith
              rw [arg_eq]
           ≤ abs (seqOf f m - seqOf f’ m)
              + abs (seqOf g m - seqOf g’ m) :=
            by apply abs_add_le
            < ε0 / 2 + ε0 / 2 :=
            add_lt_add (hNf m (le_of_max_le_left hm))
              (hNg m (le_of_max_le_right hm))
           = ε0 :=
            by simp
end CauchySeq
```

To prove that $f + g approx f ^ ( ' ) + g ^ ( ' )$ , we are given an $epsilon _ ( o d o t ) > o d o t$ and must show that there exists a number N such that


$ forall sans(m) , sans(m) >= sans(N) -> sans(a b s) ( sans(s e q 0 f) ( sans(f) + sans(g) ) sans(m) - sans(s e q 0 f) ( sans(f) ^ ( i n t e r c a l ) + sans(g) ^ ( i n t e r c a l ) ) sans(m) ) < epsilon _ ( sans(o) ) $


To obtain $N _ ( r )$ we use $sans(f) approx sans(f) ^ ( ' )$ and $frak( g ) approx frak( g ) ^ ( ' )$ . The equivalence $sans(f) approx sans(f) ^ ( ' )$ gives us for any $epsilon >$ 0 a number Nf such that abs (seqOf f m - seqOf $f^(')(sans(m)) < epsilon$ for all $( frak( m ) ) >= ( sans(N f) )$ . The fact $frak( g ) approx frak( g ) ^ ( ' )$ gives us a number Ng with a similar property. For the calculations to work out in the end, we take the numbers Nf and Ng for $epsilon : = epsilon _ ( 0 ) / 2$ Then we choose N to be the maximum of Nf and Ng, so that we get the inequalities for any $( frak( m ) ) >= ( sans(N) ) .$ The calc block at the end of the proof establishes that, for all $( frak( m ) ) >= ( sans(N) ) ,$


$ sans(a b s) ( sans(s e q 0 f) ( sans(f) + sans(g) ) sans(m) - sans(s e q 0 f) ( sans(f) ^ ( ' ) + sans(g) ^ ( ' ) ) sans(m) ) < epsilon _ ( circle.tiny ) $


Having shown that addition on Cauchy sequences is compatible with $approx _ ( r )$ we can define addition on Real:

```txt
namespace Real

instance Add : Add Real :=
{ add := Quotient.lift₂ (fun a b : CauchySeq → [a + b)
    (by
       intro a b a’ b’ ha hb
       apply Quotient.sound
       exact CauchySeq.Setoid_add ha hb) }
```

end Real

We could continue like this with multiplication and other operators. In summary, real numbers are defined as a quotient over Cauchy sequences, which are in turn defined as a subtype of N → Q.

*Alternative Definitions of the Real Numbers* In mathlib, the construction of the real numbers is essentially as described above. Some definitions are stated in a more general fashion to allow construction of other algebraic structures, such as the p-adic numbers \[18\].

Alternatively, the real numbers can be defined using Dedekind cuts. A number r : R is then represented as the set of numbers $mono(x : Q)$ such that x \< r. Another alternative, which does not depend on Q, is to define R using binary sequences N → Bool. The elements of the sequence represent the number’s digits. This works particularly well if we only need the real interval \[0, 1\].

= 14.3 Final Exhortation <final-exhortation>

We have now reached the end of this guide. You now know fundamental theory and techniques in interactive theorem proving as well as some application areas. Although we used Lean, what you have learned should translate to other systems, especially those based on simple or dependent type theory. And you ought to be able to read most scientific papers in the area.

Even if you do not choose to pursue a career in theorem proving, the authors hope you will bring proof assistants with you and use them when it makes sense, either because of their high trustworthiness or because of their convenience for keeping track of complex proof goals.

If you continue using Lean, the natural next step would be to familiarize yourself with mathlib and its documentation. If you use Lean outside a class context, you will often find yourself looking up definitions and theorems. You will surely find the \#find command useful.1 And most Lean users use the Lean Zulip chat.2

= 14.4 Summary of Newly Introduced Lean Constructs <summary-of-newly-introduced-lean-constructs>

= Diagnostic Command <diagnostic-command>

\#find looks up a definition or theorem by pattern matching

1#link("https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Find.html")[https:\/\/leanprover-community.github.io\/mathlib4\_docs\/Mathlib\/Tactic\/Find.html]

2#link("https://leanprover.zulipchat.com/")[https:\/\/leanprover.zulipchat.com\/]

= Bibliography <bibliography>

\[1\] The Lean 4 Manual. 2021. #link("https://leanprover.github.io/lean4/doc/")[https:\/\/leanprover.github.io\/lean4\/doc\/].

\[2\] J. Avigad, L. de Moura, and J. Roesch. Programming in Lean. 2016.

\[3\] H. P. Barendregt, W. Dekkers, and R. Statman. Lambda Calculus with Types. Perspectives in logic. Cambridge University Press, 2013.

\[4\] K. Buzzard, J. Commelin, and P. Massot. Formalising perfectoid spaces. In J. Blanchette and C. Hritcu, editors, CPP 2020, pages 299–312. ACM, 2020.

\[5\] M. Carneiro. The type theory of Lean. MSc thesis, Carnegie Mellon University, 2019. #link("https://github.com/digama0/lean-type-theory/releases/download/v1.0/main.pdf")[https:\/\/github.com\/digama0\/lean-type-theory\/releases\/download\/v1.0\/main.pdf].

\[6\] G. Gonthier. Formal proof—the Four-Color Theorem. Notices AMS, 55(11):1382–1393, 2008. #link("https://www.ams.org/notices/200811/tx081101382p.pdf")[https:\/\/www.ams.org\/notices\/200811\/tx081101382p.pdf].

\[7\] G. Gonthier, A. Asperti, J. Avigad, Y. Bertot, C. Cohen, F. Garillot, S. L. Roux, A. Mahboubi, R. O’Connor, S. O. Biha, I. Pasca, L. Rideau, A. Solovyev, E. Tassi, and L. Théry. A machine-checked proof of the Odd Order Theorem. In S. Blazy, C. Paulin-Mohring, and D. Pichardie, editors, ITP 2013, volume 7998 of Lecture Notes in Computer Science, pages 163–179. Springer, 2013. #link("https://hal.inria.fr/hal-00816699/document")[https:\/\/hal.inria.fr\/hal-00816699\/document].

\[8\] K. Gopinathan and I. Sergey. Certifying certainty and uncertainty in approximate membership query structures. In S. K. Lahiri and C. Wang, editors, CAV 2020, Part II, volume 12225 of Lecture Notes in Computer Science, pages 279–303. Springer, 2020. #link("https://arxiv.org/abs/2004.13312")[https:\/\/arxiv.org\/abs\/2004.13312].

\[9\] R. Gu, Z. Shao, H. Chen, X. N. Wu, J. Kim, V. Sjöberg, and D. Costanzo. CertiKOS: An extensible architecture for building certified concurrent OS kernels. In K. Keeton and T. Roscoe, editors, OSDI 2016, pages 653–669. USENIX Association, 2016. #link("https://www.usenix.org/system/files/conference/osdi16/osdi16-gu.pdf")[https:\/\/www.usenix.org\/system\/files\/conference\/osdi16\/osdi16-gu.pdf].

\[10\] T. C. Hales, M. Adams, G. Bauer, D. T. Dang, J. Harrison, T. L. Hoang, C. Kaliszyk, V. Magron, S. McLaughlin, T. T. Nguyen, T. Q. Nguyen, T. Nipkow, S. Obua, J. Pleso, J. Rute, A. Solovyev, A. H. T. Ta, T. N. Tran, D. T. Trieu, J. Urban, K. K. Vu, and R. Zumkeller. A formal proof of the Kepler conjecture. CoRR, abs\/1501.02155, 2015. #link("http://arxiv.org/abs/1501.02155")[http:\/\/arxiv.org\/abs\/1501.02155].

\[11\] J. Harrison. Formal verification at Intel. In LICS 2003, pages 45–54. IEEE Computer Society, 2003. #link("https://ieeexplore.ieee.org/document/1210044")[https:\/\/ieeexplore.ieee.org\/document\/1210044].

\[12\] J. Harrison, J. Urban, and F. Wiedijk. History of interactive theorem proving. In J. H. Siekmann, editor, Computational Logic, volume 9 of Handbook of the History of Logic, pages 135–214. Elsevier, 2014. #link("https://www.cl.cam.ac.uk/~jrh13/papers/joerg.pdf")[https:\/\/www.cl.cam.ac.uk\/~jrh13\/papers\/joerg.pdf].

\[13\] S. K. Jeremy Avigad, Leonardo de Moura and S. Ullrich. Theorem Proving in Lean 4. 2021. #link("https://leanprover.github.io/theorem_proving_in_lean4/")[https:\/\/leanprover.github.io\/theorem\_proving\_in\_lean4\/].

\[14\] G. Klein, J. Andronick, K. Elphinstone, G. Heiser, D. Cock, P. Derrin, D. Elkaduwe, K. Engelhardt, R. Kolanski, M. Norrish, T. Sewell, H. Tuch, and S. Winwood. seL4: Formal verification of an operating-system kernel. Commun. ACM, 53(6):107–115, 2010. #link("https://www.researchgate.net/profile/Gernot_Heiser/publication/220910193_SeL4_Formal_verification_of_an_OS_kernel/links/09e4150f00292a0329000000/SeL4-Formal-verification-of-an-OS-kernel.pdf")[https:\/\/www.researchgate.net\/]profile\/Gernot\_Heiser\/publication\/220910193\_SeL4\_Formal#link("https://www.researchgate.net/profile/Gernot_Heiser/publication/220910193_SeL4_Formal_verification_of_an_OS_kernel/links/09e4150f00292a0329000000/SeL4-Formal-verification-of-an-OS-kernel.pdf")[verification\_of\_an\_OS\_kernel\/links\/09e4150f00292a0329000000\/SeL4-Formal-verification-of-an-OS-kernel.pdf].

\[15\] D. E. Knuth. The TEXbook. Addison-Wesley, 1986.

\[16\] R. Kumar, M. O. Myreen, M. Norrish, and S. Owens. CakeML: A verified implementation of ML. In S. Jagannathan and P. Sewell, editors, POPL 2014, pages 179–192. ACM, 2014. #link("https://cakeml.org/popl14.pdf")[https:\/\/cakeml.org\/popl14.pdf].

\[17\] X. Leroy. A formally verified compiler back-end. J. Automated Reasoning, 43(4):363–446, 2009. #link("https://arxiv.org/pdf/0902.2137.pdf")[https:\/\/arxiv.org\/pdf\/0902.2137.pdf].

\[18\] R. Y. Lewis. A formal proof of Hensel’s lemma over the p-adic integers. In A. Mahboubi and M. O. Myreen, editors, CPP 2019, pages 15–26. ACM, 2019. #link("https://arxiv.org/pdf/1909.11342.pdf")[https:\/\/arxiv.org\/pdf\/1909.11342.pdf].

\[19\] J. Limperg and A. H. From. Aesop: White-box best-first proof search for Lean. In B. Pientka and S. Zdancewic, editors, CPP ’23. ACM, 2023. #link("https://people.compute.dtu.dk/ahfrom/aesop-camera-ready.pdf")[https:\/\/people.compute.dtu.dk\/ahfrom\/aesop-camera-ready.pdf].

\[20\] A. Lochbihler. Verifying a compiler for Java threads. In A. D. Gordon, editor, ESOP 2010, volume 6012 of Lecture Notes in Computer Science, pages 427–447. Springer, 2010. #link("https://link.springer.com/content/pdf/10.1007/978-3-642-11957-6_23.pdf")[https:\/\/link.springer.com\/content\/pdf\/10.1007\/978-3-642-11957-6\_23.pdf].

\[21\] The mathlib Community. The Lean mathematical library. In J. Blanchette and C. Hrit,cu, editors, CPP 2020, pages 367–381. ACM, 2020. #link("https://arxiv.org/pdf/1910.09336.pdf")[https:\/\/arxiv.org\/pdf\/1910.09336.pdf].

\[22\] R. Nederpelt and H. Geuvers. Type Theory and Formal Proof: An Introduction. Cambridge University Press, 2014.

\[23\] T. Nipkow and G. Klein. Concrete Semantics: With Isabelle\/HOL. Springer, 2014. #link("http://www.concrete-semantics.org/concrete-semantics.pdf")[http:\/\/www.concrete-semantics.org\/concrete-semantics.pdf].

\[24\] B. O’Sullivan, D. Stewart, and J. Goerzen. Real World Haskell. O’Reilly, 2008. #link("http://book.realworldhaskell.org/read/")[http:\/\/book.realworldhaskell.org\/read\/].

\[25\] B. C. Pierce. Types and Programming Languages. MIT Press, 2002.

\[26\] D. M. Russinoff. A mechanically checked proof of correctness of the AMD K5 floating point square root microcode. Formal Methods in System Design, 14(1):75–125, 1999. #link("https://link.springer.com/content/pdf/10.1023/A:1008669628911.pdf")[https:\/\/link.springer.com\/content\/pdf\/10.1023\/A:1008669628911.pdf].

\[27\] C. Watt. Mechanising and verifying the WebAssembly specification. In J. Andronick and A. P. Felty, editors, CPP 2018, pages 53–65. ACM, 2018. #link("https://www.cl.cam.ac.uk/~caw77/papers/mechanising-and-verifying-the-webassembly-specification.pdf")[https:\/\/www.cl.cam.ac.uk\/~caw77\/papers\/mechanising-and-verifying-the-webassembly-specification.pdf].
