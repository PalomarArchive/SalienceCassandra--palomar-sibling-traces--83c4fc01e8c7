# When path sums certify a binary tree by successive sibling contractions

**Can an observer tell from path sums alone when successive sibling contractions are justified?**

For rooted full binary trees, attach a positive integer cost to each internal value and report at each tip the sum of its strict ancestor costs. We prove a multiplicity formula at the maximum and characterize exactly when repeatedly merging the unique pair of highest records yields a complete trace. For a commutative operation, any successful trace certifies both the root value and distinct cumulative internal costs for every compatible tree.

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [Formal statements](Challenge.lean) · [Proofs](Solution.lean) · [Metadata](formalization.yaml)

## Why this question matters

This is a certificate for an inverse problem on trees. The observer sees the tip values and their totals but has no direct access to the internal keys. Strictly positive costs turn a repeated maximum into a count of possible parent vertices. Success certifies that the hidden keys were distinct in every compatible realization.

The fold takes tip values in a type A and combines children with an operation on A. Each vertex costs w of its folded value. Its key sums all internal costs on the path including itself. A record contains its tip value and the key of its parent, or zero for a single tip. A trace replaces exactly two highest records of height m by their combined value with the parent cost subtracted. The cost must fit. It finishes at one zero-height record.

With unordered grafting as the operation and total leaf mass as the cost, a folded value can retain the complete labeled history. By contrast, a fold by ordinary addition returns only the total. This distinction is why the theorem explicitly states what is recovered.

## Claims compared

**Theorem 1** · [`ElasticFrontier.top_count`](Solution.lean)

For any positive upper bound m on recorded heights, the number of records at m is twice the number of internal vertices with cumulative cost m.

**Theorem 2** · [`ElasticFrontier.complete`](Solution.lean)

Pairwise distinct internal cumulative costs imply a complete trace ending at the root value. Choosing the actual child order suffices even for an ordered operation.

**Theorem 3** · [`ElasticFrontier.sound`](Solution.lean)

For commutative operations a successful trace on any valid view forces the root value and implies all internal cumulative costs are distinct. Together the last two statements give an equivalence.

## Scope

The input records are a multiset, so multiplicities are retained. Theorems 1 and 2 assume only positive integer costs. Theorem 3 requires a commutative operation. Associativity, distinct tip values and an initial separation promise for the converse are unnecessary.

The source simulation can obtain more data to resolve ties. The formal result concerns the exact unique-pair rule before such interventions. The unordered-tree interpretation and the random integer response-size corollary in Section 5 are given in prose. The Lean claims do not cover adaptive tie resolution, the probability estimate, benchmark timings or a runtime bound.

## Sources and production

- Adaptive tree tomography (elastic_adaptive_tomography.py, adaptive and split, November 2026). The implementation contracts top records and queries extra entries on ties. This work abstracts the positive-cost rule and proves its exact success criterion and converse.

- Cophenetic metrics for phylogenetic trees, after Sokal and Rohlf (BMC Bioinformatics 14, 3 (2013), Theorem 1). Identifiability from the full cophenetic vector, including leaf depths.

Cassandra Gustafson directed this research through natural language. OpenAI models generated the mathematical arguments, examples, Lean statements and proofs, and manuscript text. Earlier conversations used ChatGPT, with exact model versions not fully recorded. No independent human peer review or claim of historical priority.

## Checking this project

The repository root is the Lean project. With the pinned Lean 4.37.1 toolchain and Mathlib v4.37.1, run

```sh
lake exe cache get
lake build Challenge Solution
lake comparator
```

Fetching the cache is optional. Use a supported Linux environment with bubblewrap for the sandboxed comparison. [Comparator](comparator.json) names the specific results. Only the statement file uses deliberate proof placeholders. The solution is independent of that file and has no proof holes. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The comparison covers the declarations selected above. It does not certify the prose, prior experiments or priority.

The source manuscript is self-contained. Run `pdflatex paper.tex` twice to regenerate it. [Apache License 2.0](LICENSE).
