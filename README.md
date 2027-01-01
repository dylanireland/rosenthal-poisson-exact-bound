# The exact Rosenthal-type bound for mean-zero random variables and p > 4

By Dylan Ireland, December 2026. Not peer reviewed. Corrections are welcome: please open an issue.

The paper is on Hexagon: [hexagon:2612.07607](https://hexagonmath.org/2612.07607).

Add n independent random errors X_1, ..., X_n. Each of them is zero on average, but they can have different distributions, and
these can be lopsided. How large can the sum S be?

The average of S^2 is easy. It is the sum B of the averages of the X_i^2. The average of |S|^p for a number p > 2 gives more
weight to rare large values, and there is no such formula. But H. P. Rosenthal proved in 1970 [1] that two numbers control it: B, and
the sum A of the averages of the |X_i|^p. The average of |S|^p is at most a constant times the larger one of A and B^(p/2). The
constant depends only on p.

The paper in this repository, [paper.tex](paper.tex), finds the best constant for all p >= 4. It is

    (1/e) (|0-1|^p/0! + |1-1|^p/1! + |2-1|^p/2! + |3-1|^p/3! + ...),

for example 6.6771 for p = 4.5 and 11.7358 for p = 5. This is the average of |P - 1|^p for a Poisson variable P with mean 1. In
general the largest possible value of the average of |S|^p for given A and B belongs to a Poisson variable, too.

In words: the worst case is a sum of very many errors of the same kind. Each of them has one fixed size with a very small
probability, and otherwise it is almost zero.

## A small example

Take a coin that shows heads with probability 1/n, throw it n times, and let S be the number of heads minus 1. Then S is a sum of n
independent errors that are zero on average. For p = 4 one can compute everything by hand: A and B are a little smaller than 1, and
the average of S^4 is

    (1 - 1/n) (4 - 9/n + 6/n^2).

For n = 2 this is 1/2, for n = 10 it is 2.844, and for large n it comes as close to 4 as one wants. The best constant for p = 4 is 4.

## The answer for all p

| p | largest average of the p-th power of S | who |
| --- | --- | --- |
| 2 < p <= 3 | A + B^(p/2) E abs(Z)^p, Z a standard normal variable | I. S. Tyurin [2], I. Pinelis [3] |
| 3 < p < 4 | the same formula | P. Ivanisvili [7]; later also companion paper [4] |
| p = 4, 6, 8, ... | Poisson variable (for p = 4 both formulas agree) | E. V. Bestsennaya and S. A. Utev [5] |
| 4 < p < 5 | Poisson variable | P. Ivanisvili [7] in two extreme cases; in general this paper (December 25, 2026, computer-assisted) and X. Chen and others [8] (December 26, 2026, another method) |
| p >= 5 | Poisson variable | stated by I. Pinelis [3], new proof in this paper |

That the constant above is the best one for all p >= 4 was conjectured by R. Ibragimov and Sh. Sharakhmetov in 2001 [6].

## A statement that is not true in general

For p >= 5 the formula was stated in 2015 in a stronger form [3, Theorem 1.3]. There is one more independent error Y, which is zero on
average, but whose size does not count in A and B. The paper shows by an example that this stronger form is not true. For p = 5 let

- Y have the values -10, 1, 70, 0 with the probabilities 0.090, 0.830, 0.001, 0.079, and
- X_1 have the values 16, -12, 0 with the probabilities 0.00003, 0.00004, 0.99993.

Then the average of |Y + X_1|^5 is 1689812.480, and the formula gives a number below 1689812.361. The paper also shows which step of
the proof fails. The same step is used there without Y. In that case the formula is true, and the paper has a new proof for p >= 5,
about one page long and without a computer.

For 4 < p < 5 Pinelis had only suggested the stronger form. Samuel Mausberg showed before this paper, in a manuscript of December 15,
2026 [9], that it fails there for all A and B, with an error Y that has only two values and is symmetric. The first versions of this
paper did not mention that work.

## Random vectors

For p >= 5 the same bound is true if the errors are random vectors in a Hilbert space, for example in the plane, and |S| is the length of
S. This was added in January 2027, with a proof without a computer. For 4 < p < 5 the paper proves that the constant above is the right one for
vectors, too. This rests on one more computation: `sh run_tangent.sh` checks it in about two minutes, and the last line has to be CONFIRMED. The bound for given A and B is proved there for vectors on two lines or on orthogonal lines, and is open in general. For p <= 4 see P. Ivanisvili [7]. For
symmetric random vectors S. A. Utev found in 1985 that the best constant is the same as for numbers (according to B. Naimark and E.
Ostrovsky [10]).

## What rests on a computation

The proof for 4 < p < 5 is computer-assisted. The paper reduces the claim by hand to two inequalities for integrals that depend on two
numbers. Two programs prove them for whole boxes of these two numbers at the same time, with bounds for all errors:

- verify.cpp uses ordinary floating point numbers with safety margins.
- interval.cpp uses interval arithmetic with outward rounding, also for the sine, the cosine and the exponential function.

They share no code, and they use different boxes and different formulas. Each of them alone would be enough. The rest of the paper does
not need them.

## Check it

    python3 counterexample.py
    python3 second_check.py
    c++ -O2 -std=c++17 -ffp-contract=off -pthread -o interval interval.cpp && ./interval
    c++ -O2 -std=c++17 -o verify verify.cpp && ./verify

The last line of each program has to be CONFIRMED. The Python programs need Python 3.8 or later and no other packages. The first one
checks the example above with exact fractions and takes less than a second. The second one takes about ten seconds. It tests the theorem
on 6000 random families of errors, and every step of the proofs at random points. The other two are the programs of the proof. They need
a C++ compiler. The program interval.cpp takes about one minute of processor time and verify.cpp about two to five minutes and 500 MB of memory.

How the work was made is stated in the Acknowledgments of the paper.

## References

1. H. P. Rosenthal, [On the subspaces of L^p (p > 2) spanned by sequences of independent random
   variables](https://doi.org/10.1007/BF02771562), Israel J. Math. 8 (1970), 273-303.
2. I. S. Tyurin, [Some optimal bounds in the central limit theorem using zero biasing](https://doi.org/10.1016/j.spl.2011.11.010),
   Statist. Probab. Lett. 82 (2012), 514-518.
3. I. Pinelis, [Exact Rosenthal-type bounds](https://arxiv.org/abs/1304.4609v5), Ann. Probab. 43 (2015), 2511-2544.
4. D. Ireland, [The exact Rosenthal-type bound for mean-zero random variables and 3 < p < 4](https://hexagonmath.org/2612.07589), 2026.
5. E. V. Bestsennaya and S. A. Utev, [Supremum of an even moment of sums of independent random
   variables](https://doi.org/10.1007/BF00970172), Siberian Math. J. 32 (1991), 139-141.
6. R. Ibragimov and Sh. Sharakhmetov, [The exact constant in the Rosenthal inequality for random variables with mean
   zero](https://doi.org/10.1137/S0040585X97978762), Theory Probab. Appl. 46 (2002), 127-132.
7. P. Ivanisvili, [The exact Rosenthal bound for independent zero-mean summands when 3 <= p <= 4, and in the two extreme regimes when
   4 < p < 5](https://paatai.github.io/ai-proofs/rosenthal-3-4/rosenthal-exact-bound.pdf), manuscript, October 27, 2026.
8. X. Chen, H. Hu, Y. Hu, J. Li, W. Wang and L. Yang, [The completion of the exact Rosenthal bound and the transition at the fourth
   moment](https://arxiv.org/abs/2612.42521), arXiv:2612.42521, December 26, 2026.
9. S. Mausberg, [A symmetric shift in the exact Rosenthal
   bound](https://github.com/SamMausberg/arithmetic-reconstruction/blob/v2026.12.15/manuscript/chapters/moments23.tex), chapter of
   "Arithmetic reconstruction", manuscript, December 15, 2026.
10. B. Naimark and E. Ostrovsky, [Exact constants in the Rosenthal moment inequalities for sums of independent centered random
    variables](https://arxiv.org/abs/math/0411614), preprint, 2004.

## License and citation

Programs: MIT License. Paper and text: CC BY 4.0. See [LICENSE](LICENSE) and [LICENSE-TEXT.md](LICENSE-TEXT.md). To cite this
work, use [CITATION.cff](CITATION.cff) or the "Cite this repository" button on GitHub.
