#import "@preview/shiroa:0.4.0": *

#show: book

#book-meta(
  title: "The Hitchhiker's Guide to Logical Verification",
  authors: ("Anne Baanen", "Alexander Bentkamp", "Jasmin Blanchette", "Johannes Hölzl", "Jannis Limperg"),
  repository: "https://github.com/lean-forward/logical_verification_2026",
  summary: [
    - #chapter("chapters/01-the-hitchhiker-s-guide-to-logical-verification.typ")[The Hitchhiker’s Guide to Logical Verification]
    - #chapter("chapters/02-preface.typ")[Preface]
    - #chapter("chapters/03-1-types-and-terms.typ")[1\. Types and Terms]
    - #chapter("chapters/04-2-programs-and-theorems.typ")[2\. Programs and Theorems]
    - #chapter("chapters/05-3-backward-proofs.typ")[3\. Backward Proofs]
    - #chapter("chapters/06-4-forward-proofs.typ")[4\. Forward Proofs]
    - #chapter("chapters/07-5-functional-programming.typ")[5\. Functional Programming]
    - #chapter("chapters/08-6-inductive-predicates.typ")[6\. Inductive Predicates]
    - #chapter("chapters/09-7-effectful-programming.typ")[7\. Effectful Programming]
    - #chapter("chapters/10-8-metaprogramming.typ")[8\. Metaprogramming]
    - #chapter("chapters/11-9-operational-semantics.typ")[9\. Operational Semantics]
    - #chapter("chapters/12-10-hoare-logic.typ")[10\. Hoare Logic]
    - #chapter("chapters/13-11-denotational-semantics.typ")[11\. Denotational Semantics]
    - #chapter("chapters/14-12-logical-foundations-of-mathematics.typ")[12\. Logical Foundations of Mathematics]
    - #chapter("chapters/15-13-basic-mathematical-structures.typ")[13\. Basic Mathematical Structures]
    - #chapter("chapters/16-14-rational-and-real-numbers.typ")[14\. Rational and Real Numbers]
  ],
)

// re-export page template and helpers
#import "/templates/page.typ": project
#import "/templates/helpers.typ": lean-output, example-file, callout
#let book-page = project
#let cross-link = cross-link
