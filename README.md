# Two Singular Integrals Together Characterize Parabolic Uniform Rectifiability in Every Codimension

## Parabolic heat and scalar criteria for uniform rectifiability and the sharp codimension threshold, given cited estimates

Dave Goel

Theorem numbers as in version 1 of the [paper](https://doi.org/10.5281/zenodo.25646288).

**Lean proofs of Theorems 1.1 and 1.2 and Corollary 7.1, given the cited inputs.** For positive integer d, 0 < s < d + 2 and an s-ADR measure, the three criteria in Theorem 1.1 are quantitatively equivalent. Either heat kernel works. The conclusions include the power estimate for time marginals and maximal lower truncations for the scalar kernel and every smooth spatially odd kernel with the stated derivative bounds. The compact examples in every codimension at least three require no outside hypotheses.

The kernel bounds B refer to real kernels smooth off the origin and odd under spatial reflection there. For all positive r, multiply the kernel at (rx, r²t) by r raised to s. On the closed gauge annulus from 1/2 to 2 the operator norm of its jth derivative is bounded by B j for each natural j including zero. Each positive lower cutoff keeps distances strictly greater than the cutoff.

Of the twenty-five comparisons, only the higher-codimension examples are unconditional. The other twenty-four take explicit hypotheses from the literature.

The full external theorems are not proved here. We use explicit hypotheses from Cao’s grid and plane estimates and horizontal transform theorem, Auscher–Hytönen’s testing argument, Hoffman–Jaye’s product limit and Hytönen–Liu–Yang–Yang’s maximal theorem. The direct proofs avoid Cao’s forward implication. The hypotheses are parameters of the Lean theorems. There are no custom axioms or assumed computer checks.

Here the s-ADR measures are regular with positive support diameter D. The geometric condition means s = k + 2 for an integer 0 ≤ k < d and the vertical square estimate at all support centers and every positive outer radius. The analytic tests require a uniform L² bound and almost-everywhere absolute convergence for each real L² input on every open annulus with 0 < a < b, using either heat kernel together with the scalar kernel. The alternative keeps the heat test and requires the time projection of the support in every closed support-centered ball of radius 0 < r < D to have length at least c r² for a fixed c > 0.

The proof guide gives the exact normalizations for radii, derivatives, kernels, square bounds and product errors. See [the Lean project](lean/README.md) for the claims, their hypotheses and the verification script.

Copyright (C) Dave Goel 2026–now. New material in this selection is licensed under [CC-BY-NC-SA-4.0](LICENSE).

The two files adapted from [lean-fractal-geometry](https://github.com/sascha2718/lean-fractal-geometry/tree/2f3f2589cf364811ba240b2195a583cd2228f870) retain their [Apache-2.0 license](licenses/Apache-2.0.txt).
