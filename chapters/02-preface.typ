#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "Preface", is-chapter: true)

Formal proof assistants are pieces of software designed to help their users carry out computer-checked proofs. We usually call them proof assistants, or interactive theorem provers, but a frustrated student coined the phrase “proof-preventing beasts,” and dictation software occasionally misunderstands “theorem prover” as “fear improver.” Consider yourself warned.

#[#strong[Rigorous and Formal Proofs]] Interactive theorem proving has its own terminology, starting with the notion of “proof.” A formal proof is a logical argument expressed in a logical formalism. In this context, “formal” means “logical” or “logicbased.” Logicians—the mathematicians of logics—carried out formal proofs on paper decades before the advent of computers, but nowadays formal proofs are almost always carried out using a proof assistant.

In contrast, an informal proof is what a mathematician would normally call a proof. These are often carried out in LATEX or on a blackboard, and are also called “pen-and-paper proofs.” The level of detail can vary a lot, and phrases such as “it is obvious that,” “clearly,” and “without loss of generality” move some of the proof burden onto the reader. A rigorous proof is a very detailed informal proof.

The main strength of proof assistants is that they help develop highly trustworthy, unambiguous proofs of mathematical statements, using a precise logic. They can be used to prove arbitrarily advanced results, going well beyond toy examples and logic puzzles. Formal proofs also help students understand what constitutes a valid definition or a valid proof. To quote Scott Aaronson:1

I still remember having to grade hundreds of exams where the students started out by assuming what had to be proved, or filled page after page with gibberish in the hope that, somewhere in the mess, they might accidentally have said something correct.

When we develop a new theory, formal proofs can help us explore it. They are useful when we generalize, refactor, or otherwise modify an existing proof, in much the same way as a compiler helps us develop correct programs. They offer a high level of trustworthiness, making it easier for others to review them. In addition, formal proofs can form the basis of verified computational tools \(e.g., verified computer algebra systems\).

#[#strong[Success Stories]] There have been a number of proof assistant success stories in mathematics and computer science. Some landmark results in the formalization of mathematics have been the proof of the four-color theorem by Gonthier et al. \[6\], the proof of the odd-order theorem by Gonthier et al. \[7\], the proof of the Kepler conjecture by Hales et al. \[10\], and the definition of perfectoid spaces by Buzzard et al. \[4\]. The earliest work in this area was carried out by Nicolaas de Bruijn and his colleagues starting in the 1960s in a system called AUTOMATH.2

1#link("https://www.scottaaronson.com/teaching.pdf")[https:\/\/www.scottaaronson.com\/teaching.pdf]

A few companies, including AMD \[26\] and Intel \[11\], have been using proof assistants to verify their designs. In academia, some of the milestones are the verifications of the operating system kernels seL4 \[14\] and CertiKOS \[9\] and the development of the verified compilers CompCert \[17\], JinjaThreads \[20\], and CakeML \[16\].

#[#strong[Proof Assistants]] There are many proof assistants in development or use across the world. A list of the main ones follows, grouped by their logical foundation:

set theory: Isabelle\/ZF, Metamath, Mizar;

simple type theory: HOL4, HOL Light, Isabelle\/HOL, PVS;

dependent type theory: Agda, Lean, Matita, Rocq \(formerly known as Coq\);

Lisp-like first-order logic: ACL2.

For a history of proof assistants and interactive theorem proving, we refer to Harrison, Urban, and Wiedijk’s highly informative chapter \[12\].

#[#strong[Lean]] Lean is a proof assistant developed primarily by Leonardo de Moura \(Amazon Web Services\) since 2012. Its mathematical library, mathlib, was originally developed under the leadership of Jeremy Avigad \(Carnegie Mellon University\) but is now maintained and further extended by the Lean user community \[21\].3

This guide uses Lean version v4.24.0, mathlib revision f897ebcf72cd16f8, and a few extensions collected in a small library called LoVelib.4 Although it is a research project, with some rough edges, there are several reasons why Lean is suitable to teach interactive theorem proving:

It has a highly expressive, and very interesting, logic based on the calculus of inductive constructions, a dependent type theory.

It is extended with classical axioms and quotient types, making it useful to verify mathematics.

It includes a convenient metaprogramming framework, which can be used to program custom proof automation.

It includes a modern user interface via a Visual Studio Code plugin.

It has highly readable, fairly complete documentation.

It is open source.

Lean’s core library includes only basic definitions and tools. More capabilities are provided mathlib. Despite its name, mathlib is more than a mathematical library; it provides a lot of automation on top of Lean’s core library, as one would expect from a modern proof assistant.

2#link("https://www.win.tue.nl/automath/")[https:\/\/www.win.tue.nl\/automath\/]

3#link("https://github.com/leanprover-community/mathlib4")[https:\/\/github.com\/leanprover-community\/mathlib4]

4#link("https://github.com/lean-forward/logical_verification_2026/raw/main/lean/LoVe/LoVelib.lean")[https:\/\/github.com\/lean-forward\/logical\_verification\_2026\/raw\/main\/lean\/LoVe\/ LoVelib.lean]

#[#strong[This Guide]] This guide was originally designed as a companion to the MSc-level course Logical Verification \(LoVe\) taught at the Vrije Universiteit Amsterdam. Its primary aim is to teach interactive theorem proving. Lean is the means, not an end in itself. As such, this guide is not designed to be a comprehensive Lean tutorial—for this, we recommend Theorem Proving in Lean 4 \[13\]. This guide is also no substitute for doing the exercises and homework. Theorem proving is not for spectators; it can only be learned by doing.

Specifically, the aim is that you

learn the fundamental theory and techniques of interactive theorem proving;

learn how to use logic as a precise language for modeling systems and stating properties about them;

become familiar with some areas in which proof assistants are successfully applied, such as functional programming, the semantics of imperative programming languages, and mathematics;

develop practical skills that can be applied in larger projects \(whether personal or for an MSc or PhD or in industry\);

feel able to move to another proof assistant and apply what you have learned;

get to understand the domain well enough to start reading relevant scientific papers published at international conferences such as Certified Programs and Proofs \(CPP\) and Interactive Theorem Proving \(ITP\) or in journals such as the Journal of Automated Reasoning \(JAR\).

Equipped with a good knowledge of Lean, it should be easy to move to another proof assistant based on dependent type theory, such as Agda or Rocq, or to a system based on simple type theory, such as HOL4 or Isabelle\/HOL.

An important characteristic of this guide, which it shares with Knuth’s TEXbook \[15\], is that it does not always tell the truth. To simplify the exposition, some basic but false claims are made about Lean. Most of these statements are then rectified in later chapters. Like Knuth, we feel that “this technique of deliberate lying will actually make it easier for you to learn the ideas. Once you understand a simple but false rule, it will not be hard to supplement that rule with its exceptions.”

The Lean files accompanying this guide can be found in a public repository.5 The files’ naming scheme follows this guide’s chapters; thus, LoVe07\_Effectful-Programming\_Demo.lean is the main file associated with Chapter 7 \(“Effectful Programming”\), reviewed in class, LoVe07\_EffectfulProgramming\_ExerciseSheet. lean is the exercise sheet, and LoVe07\_EffectfulProgramming\_HomeworkSheet. lean is the homework sheet.

We owe a huge debt to the authors of Theorem Proving in Lean 4 \[13\] and Concrete Semantics: With Isabelle\/HOL \[23\], who have taught us Lean and programming language semantics. Many of their ideas appear in this guide.

We thank Robert Lewis and Assia Mahboubi for their useful comments on this guide’s organization and focus. We thank Kiran Gopinathan and Ilya Sergey for sharing the anecdote reported in footnote 3 of Chapter 2 and letting us share it further. We thank Daniel Fabian for designing the first tablet-optimized version of this guide. We thank Paul Chisholm for authoring some of the comments in the associated Lean files. We thank Pietro Monticone for helping keep the Lean files up to date as Lean and mathlib evolved. We thank Moritz Roos for completing a proof about the real numbers, which is now included in the main Lean file associated with Chapter 14. We thank Henrik Böving for his comments on the Lean files associated with the guide. We thank Mark Summerfield for his many textual suggestions. Finally, we thank Fabian Axer Avila, Chris Bailey, Kevin Buzzard, Paul Chisholm, Dominique Danco, Raufs Dunamalijevs, Wan Fokkink, Lina Gerlach, Alexandra Graß, Robert Lewis, Alexandre Rademaker, Antonius Danny Reyes, Robert Schütz, Kristina Sojakova, Patrick Thomas, Balazs Toth, Huub Vromen, Floris Westerman, Wijnand van Woerkom, and Yiming Xu for reporting typos and some more serious errors they found in earlier editions of this guide. Should you find some mistakes in this text, please let the corresponding author know.6

5#link("https://github.com/lean-forward/logical_verification_2026")[https:\/\/github.com\/lean-forward\/logical\_verification\_2026]

#[#strong[Special Symbols]] In this guide, we assume that you will be using Visual Studio Code and its “lean4” extension to edit .lean files. Visual Studio Code lets you enter Unicode symbols by typing backslash  followed by an ASCII identifier. For example, →, ∀, or ∈ can be entered by typing -\>, , or and pressing the tab key or the space bar. We will freely use these notations. For reference, we provide a list of the main non-ASCII symbols that are used in this guide and, for each, one of its ASCII representations. By hovering over a symbol in Visual Studio Code while holding the control or command key pressed, you will see the different ways in which it can be entered.

#table(
  columns: 6,
  [$not$], [\\not], [$and$], [\\and], [$or$], [\\or], [$->$], [\\-\>], [$<->$], [\\\<-\>], [$forall$], [\\fo], [$exists$], [\\ex], [$<=$], [\\\<=], [$>=$], [\\\>=], [$!=$], [\\neq], [$approx$], [\\#[#sub[]]], [$times$], [\\x], [$circle.tiny$], [\\circ], [$emptyset$], [\\emptysetty], [$union$], [\\union], [$inter$], [\\intersect], [$in$], [\\in], [$d o w n a r r o w$], [\\downleftharpoon], [$b i g c i r c$], [\\bigcirc], [$<-$], [\\\<-], [$|->$], [\\mapsto], [$=>$], [\\=\>], [$==>$], [\\==\>], [$l l b r a c k e t$], [\\\[\[], [$r r b r a c k e t$], [\\rrbracket], [$dot$], [\\.], [$alpha$], [\\a], [$beta$], [\\b], [$gamma$], [\\g], [$epsilon$], [\\e], [$sigma$], [\\s], [$""_(0)$], [\\0], [$""_(1)$], [\\1], [$""_(2)$], [\\2], [$""_(3)$], [\\3], [$""_(4)$], [\\4], [$""_(5)$], [\\5], [$""_(6)$], [\\6], [$""_(7)$], [\\7], [$""_(8)$], [\\8], [$""_(9)$], [\\9], [], []
)

6Jasmin Blanchette \(#link("mailto:jasmin.blanchette@ifi.lmu.de")[jasmin.blanchette\@ifi.lmu.de]\)

#[#strong[Part I]]

#[#strong[Basics]]
