# Sharp Normalization Exponents, a $19\times$ Rescaled-Vandermonde Contraction, Linear-Exponent Bounded-$\omega(n)$ Factoring, and Resolution of the $c = 1$ Endpoint for Abundance-Oracle Factorization

**Author:** Lluis Eriksson  
**Target Preprint:** Joseph M. Shunia, *Deterministic integer factorization from abundance decisions*, `arXiv:2611.34242v1` (2026)  
**Licenses:** MIT (code, Lean 4.35.0 proofs, verification certificates) / CC-BY-4.0 (manuscript & figures)

## Main Results

1. **Theorem 1 ($16\times$ Sharp Normalization Threshold & $19\times$ Rescaled-Vandermonde Contraction):**
   - **Lemma 3.2:** Reduces Shunia's $J \ge 16\lceil\log_2 n\rceil$ by **$16\times$** to $J \ge \max(2, \lceil\log_2 w\rceil)$ via an elementary odd-square telescoping tail bound $3^{-(J+1)} + \frac{1}{6}5^{-(J-1)} < 2^{-(J+1)}$ ($J \ge 2$), sharp within $2$ on $w = 2p$.
   - **Theorem 3.1:** Rescaling the Hankel system to $\mu_i = B/q_i \in [1, 3]$, exploiting exact integer factorial Vandermonde cancellation ($n^{12} \to n^4$, universal constant $K_3(\ell) < 2^{53}$), and partitioning $[\log_2 q_1, \log_2(3q_1)]$ ($\log_2 3 > 19/12$ via $3^{12} = 531441 > 524288 = 2^{19}$) contracts Shunia's $J = 48(1+M)^2$ by **$19\times$** to $J = \lceil(48M^2 + 636M)/19\rceil + 1$ (and $4M^2 + 31M + 1$ on $[q_1, 2q_1]$), shrinking query bit-length by **$361\times$**.
2. **Theorem 2 (Linear-$J$ Bounded-$\omega(n)$ Collapse & $7.5$-Degree Sieve Compression):**
   - When $\omega(n) \le k$, $2k$ nonadaptive divisor sums at linear exponent $J = \lceil(48kM+636k)/19\rceil + 1$ ($J = 4M + 10$ with $4$ samples for $k = 2$, even for twin primes) factor $n$ deterministically, collapsing abundance queries from $O((\log n)^4)$ to $O(k^2(\log n)^2)$.
   - Tightening Baker–Harman–Pintz ($0.475 = 19/40$) compresses Algorithm 1's sieve bound $U = 2H^2$ from $O((\log x)^{16})$ to $O((\log x)^{17/2})$ (or $O((\log x)^{10})$ with integer power $H \ge (\lceil\log_2 x\rceil + 2)^5$).
3. **Theorem 3 (Resolution of Shunia's Open Endpoint $c = 1$ in Theorem 5.2):**
   - Smooth prime density with optimal prime-power allocation (exponent $2$ on $[y, \sqrt{2}y]$, exponent $1$ on $(\sqrt{2}y, w]$) yields strict second-order deficit $I_{\mathrm{smooth}}(z) = 2 - \frac{4(\sqrt{2}-1)}{\sqrt{\log z}\log\log z} + o(\dots) < 2$.
   - Under any quasi-RH $\Theta < 1$ (combining Diamond–Pintz oscillation at $\Theta = 1/2$ with a Landau–Mellin theorem for $\Theta \in (1/2, 1)$ overcoming both the $+\frac{1}{\sqrt{y}\log y}$ Chebyshev bias and the $O(y^{2(\Theta-1)+2\varepsilon})$ upper-cutoff error), prime oscillations produce infinitely many squarefree abundant integers with $P^-(z) > \sqrt{\log z}$.

## Verification & Reproducibility

- **Lean 4.35.0 (`lean/AbundantFactoring.lean`):** 20 constructive theorems, `0 sorry`, `0 Classical.choice`, zero external deps, `-DwarningAsError=true`.
- **Zero-Float Verifier (`verification/verify_abundant_factoring.py`):** 16 SHA-256 certificates (`MANIFEST_SHA256 = 09315cd7335d505f489587296ea44ccb817f31288ace6e0ebaa76325abc044be`).
- **Adversarial Test Suite (`tests/test_adversarial.py`):** 56/56 passing tests including AST zero-float audit.
