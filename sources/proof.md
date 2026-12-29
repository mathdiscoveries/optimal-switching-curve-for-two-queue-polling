# Proof: the optimal switching curve of the two-queue exhaustive polling system

> This package omits the external scripts described here.

The statement proved is the one in `target.md`, and its notation is used throughout. Two standard facts are cited: Wald's identity, and the key renewal theorem in its nonlattice and lattice forms (W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, Chapter XI). Everything else is proved here. Three finite calculations (two exact rational tables in §9 and the numerical bracket for τ in §7) are carried out by the external script.

## 0. Conventions

Recall h = q − p, r = p/q < 1, L = p/h, s = 1 − t. Put μ = q + ps. From p t² − t + p = 0:

(0.1) p = t/(1+t²), h = s²/(1+t²), p/h = t/s², r = t/(s+t²), μ = 1/(1+t²), p/μ = t.

Put H(x) = 0 for x ≤ 0 and C(x) = min(1, max(0, x)). A *trial sequence* is i.i.d.; each trial is a service (probability q) or an arrival (probability p). S_n and A_n count services and arrivals among the first n trials.

The total population is N = i + j. Under every policy it goes up by 1 with probability p and down by 1 with probability q (when positive) at each event. Let τ_0 be the number of events until it reaches 0. Then P(τ_0 > m) decays geometrically in m, and E τ_0 = N/h from population N.

A sequence (X(j)), j ≥ 0, has *linear growth* if X(j) = O(1 + j). Let 𝒳 be the set of nondecreasing sequences X ≥ 0 with X(0) = 0 and linear growth. For X ∈ 𝒳 write W = H^{-1}∘X, and for i ≥ 1, j ≥ 0 put

P(i,j) = E Σ_{n≥0} C(i − S_n − W(j + A_n)), P(0,j) = 0, Y(i,j) = H(W(j) − i).

Terms with S_n ≥ i vanish, so 0 ≤ P(i,j) ≤ E #{n : S_n < i} = i/q.

## 1. The functions H, P, Y

**Lemma 1.** For all real x, q H(x+1) + p H(x−1) − H(x) = 1 − C(−x). Also H(k+1) − H(k) = (1 − r^{k+1})/h for integers k ≥ 0. Hence H is convex and strictly increasing on [0,∞), with slopes in [1/q, 1/h), and H(1) = 1/q.

*Proof.* The increment is (1 − L r^k (1−r))/h, and L(1−r) = (p/h)(h/q) = r. The first slope is (1−r)/h = 1/q. For the identity, both sides are linear between consecutive integers, so integers x = k suffice. For k ≥ 1 the linear part of H contributes (q−p)/h = 1, the constants cancel, and the powers of r contribute (L/h) r^{k−1}(q r² − r + p) = 0. For k = 0 the left side is q H(1) = 1 = 1 − C(0). For k ≤ −1 the left side is 0 and C(−k) = 1. ∎

**Lemma 2.** Let X ∈ 𝒳, and put D(i,j) = P(i,j) − Y(i,j) for i ≥ 1 and D(0,j) = −X(j). Then for i ≥ 1, j ≥ 0

(1.1) D(i,j) = 1 + q D(i−1,j) + p [P(i,j+1) − Y(i+1,j)].

Moreover D(i,j) is negative, zero or positive according as i < W(j), i = W(j) or i > W(j), and max(D(i,j), 0) = P(i,j), max(−D(i,j), 0) = Y(i,j).

*Proof.* Conditioning on the first trial gives P(i,j) = C(i − W(j)) + q P(i−1,j) + p P(i,j+1). This includes i = 1, because after one service all terms vanish. Lemma 1 at x = W(j) − i gives

Y(i,j) = q H(W(j) − i + 1) + p Y(i+1,j) − 1 + C(i − W(j)).

Here H(W(j) − i + 1) equals Y(i−1,j) if i > 1 and X(j) if i = 1. Subtracting gives (1.1).

If i ≤ W(j), then i − S_n − W(j+A_n) ≤ i − W(j) ≤ 0, since W is nondecreasing. So P(i,j) = 0, while Y(i,j) > 0 if i < W(j) and Y(i,j) = 0 if i = W(j). If i > W(j), then Y(i,j) = 0, and the term n = 0 gives P(i,j) ≥ C(i − W(j)) > 0. ∎

## 2. The fixed point

For X ∈ 𝒳 and j ≥ 1 put

U_X(j) = j + p [X(j+1) + Y(1,j) − P(j+1,0)], (TX)(j) = max(0, U_X(j)), (TX)(0) = 0.

**(a) T is monotone.** If X ≤ X' pointwise, then W ≤ W', so Y increases and P decreases. Hence U_X ≤ U_{X'} and TX ≤ TX'.

**(b) U_X(j+1) − U_X(j) ≥ 1 − r > 0 for j ≥ 1.** X(j+1) and Y(1,j) are nondecreasing in j. We show P(i+1,0) − P(i,0) ≤ 1/q for i ≥ 1. Let σ be the number of trials up to and including the first service, so E σ = 1/q. The terms n < σ of P(i+1,0) contribute at most E σ. The terms n ≥ σ contribute E P(i, A_σ) ≤ P(i,0), because P(i,j) is nonincreasing in j. So the increment of U_X is at least 1 − p/q. In particular TX is nondecreasing.

**(c) Linear majorant.** Let M ≥ 1/h and B ≥ pM/h. Put X̄(0) = 0 and X̄(j) = Mj + B for j ≥ 1. We claim that X ≤ X̄ implies TX ≤ X̄. By (a) it is enough to bound TX̄. Since Y(1,j) = H(W(j) − 1) ≤ X̄(j) and P ≥ 0,

U_{X̄}(j) ≤ j + p[M(j+1) + B + Mj + B] = j(1 + 2pM) + pM + 2pB ≤ Mj + B,

because 1 + 2pM ≤ M (as hM ≥ 1) and pM ≤ hB.

By (b) and (c), T maps 𝒳 to 𝒳.

**(d) Existence.** Let X_0 = 0 and X_{m+1} = T X_m. By (a) and (c) this sequence increases to a limit X ≤ X̄, which is nondecreasing, so X ∈ 𝒳. The corresponding W_m increase to W. C and H are continuous, and the sums defining P(i,j) are dominated by #{n : S_n < i}, which has finite mean. So we may pass to the limit, and X = TX.

The same argument works from any Z ∈ 𝒳 with TZ ≥ Z: choose M, B with Z ≤ X̄. Then T^m Z increases to a fixed point in 𝒳 that is ≥ Z.

## 3. Every fixed point in 𝒳 represents v

Let X ∈ 𝒳 with TX = X, and let W, P, Y, D be as above. Put R_n = Σ_{i=0}^{n} D(i, n−i). Then R_0 = −X(0) = 0.

**Direction of the recursion: R_n ≤ q R_{n−1} + p R_{n+1} for n ≥ 1.** Sum (1.1) over 1 ≤ i ≤ n on the diagonal i + j = n:

Σ_{i=1}^{n} D(i,n−i) = n + q R_{n−1} + p [ Σ_{i=1}^{n} P(i,n+1−i) − Σ_{i=2}^{n+1} Y(i,n+1−i) ].

Since D = P − Y for i ≥ 1, the bracket equals

R_{n+1} − D(0,n+1) − P(n+1,0) + Y(1,n) = R_{n+1} + X(n+1) + Y(1,n) − P(n+1,0).

So Σ_{i=1}^{n} D(i,n−i) = q R_{n−1} + p R_{n+1} + U_X(n). Add D(0,n) = −X(n) = −max(0, U_X(n)) ≤ −U_X(n). This gives the inequality, with equality when U_X(n) ≥ 0.

**R_n ≤ 0.** Since |D(i,j)| ≤ i/q + X(j), R_n = O((1+n)²). Let Z_m be the total-population walk from n, stopped at 0. The inequality gives R_n ≤ E R(Z_m) for every m. As R_0 = 0, Z_m ≤ n + m, and P(τ_0 > m) is geometrically small, the right side tends to 0.

**No clipping.** We have D(1,0) = P(1,0) ≥ C(1 − W(0)) = 1. If X(1) = 0, then R_1 = D(1,0) − X(1) ≥ 1 > 0, a contradiction. So X(1) > 0, that is, U_X(1) > 0. By §2(b), U_X(j) > 0 for all j ≥ 1. Hence for j ≥ 1

(3.1) X(j) = j + p [X(j+1) + H(W(j) − 1) − P(j+1,0)],

and X(j+1) − X(j) ≥ 1 − r. With X(1) > 0 = X(0) this gives 0 = W(0) < W(1) < W(2) < ..., and W(j) → ∞.

**R_n = 0.** Now R_n = q R_{n−1} + p R_{n+1} for n ≥ 1, and the argument above applies to both R and −R.

**Reconstruction on diagonals.** Put u₀(0,0) = 0. For N ≥ 1 put u₀(N,0) = 0, u₀(i,N−i) = −Σ_{l=i}^{N−1} D(l, N−1−l) for 1 ≤ i < N, and, as a convention, u₀(0,N) = u₀(N,0). Then

u₀(i+1,j) − u₀(i,j+1) = D(i,j) for all i ≥ 0, j ≥ 0.

For i ≥ 1 this is immediate. For i = 0 it says u₀(1,j) = D(0,j) (as u₀(0,j+1) = 0), which holds because R_j = 0. For i ≥ 1 let

e(i,j) = u₀(i,j) − i − q u₀(S(i,j)) − p min{u₀(i+1,j), u₀(i,j+1)}.

We show that e(i+1,j) = e(i,j+1) for i ≥ 1.

- *First term:* the difference is D(i,j). The terms −(i+1) and −i differ by −1.
- *Service terms:* u₀(S(i+1,j)) − u₀(S(i,j+1)) = D(i−1,j). For i > 1 this is u₀(i,j) − u₀(i−1,j+1). For i = 1 it is u₀(1,j) − u₀(j+1,0) = D(0,j).
- *Minima:* both contain u₀(i+1,j+1). The first minimum is u₀(i+1,j+1) + min(D(i+1,j), 0) = u₀(i+1,j+1) − Y(i+1,j). The second is u₀(i+1,j+1) − max(D(i,j+1), 0) = u₀(i+1,j+1) − P(i,j+1).

So e(i+1,j) − e(i,j+1) = D(i,j) − 1 − q D(i−1,j) − p[P(i,j+1) − Y(i+1,j)] = 0 by (1.1). Hence e(i,j) = e_N depends only on N = i + j.

**Removing the diagonal constants.** u₀ and e_N are polynomially bounded in N. Let g_0 = 0 and g_N = −E_N Σ_{m<τ_0} e_{Z_m}, where Z is the population walk started at N. This is finite and polynomially bounded, and g_N = −e_N + q g_{N−1} + p g_{N+1} for N ≥ 1. So u(i,j) = u₀(i,j) + g_{i+j} satisfies u(0,0) = 0 and

(3.2) u(i,j) = i + q u(S(i,j)) + p min{u(i+1,j), u(i,j+1)}, i ≥ 1.

**u = v.** The times between events have mean 1 and are independent of the past. So the cost that defines v is E Σ_{m<τ_0} i_m, where i_m is the busy-queue length after m events. For any policy (history-dependent, randomized) and any M, (3.2) gives

u(x) ≤ E Σ_{m<min(τ_0,M)} i_m + E[u(x_M); τ_0 > M].

The last term tends to 0 as M → ∞, by polynomial growth, N_M ≤ N_0 + M, and the geometric tail of τ_0. So u(x) is at most the cost of the policy. For the stationary policy that always attains the minimum, equality holds. Hence u = v.

**Conclusion.** The function u has the differences D. So for i ≥ 1 the D(i,j) of the statement is the D of Lemma 2, and −X(j) = D(0,j) = v(1,j) − v(j+1,0). Thus

(3.3) H(W(j)) = v(j+1,0) − v(1,j) ≥ 0.

This proves the first part of the Theorem. W is well defined and 0 = W(0) < W(1) < .... By Lemma 2, busy is the unique optimal action if i < W(j), idle is the unique optimal action if i > W(j), and both are optimal if i = W(j).

By (3.3), T has exactly one fixed point in 𝒳. Call it X. This gives a comparison tool.

**Lemma 3.** Let w be nondecreasing with w(0) = 0 and linear growth, and let Z = H∘w.
(i) If U_Z(j) ≤ Z(j) for all j ≥ 1, then W ≤ w.
(ii) If U_Z(j) ≥ Z(j) for all j ≥ 1, then W ≥ w. If in addition U_Z(j) > Z(j) at some j, then W(j) > w(j) at that j.

*Proof.* (i) TZ ≤ Z as Z ≥ 0. So T^m 0 ≤ T^m Z ≤ Z, and T^m 0 increases to X. (ii) TZ ≥ Z, so T^m Z increases to a fixed point, which is X. Hence X ≥ Z and X = TX ≥ TZ ≥ U_Z. ∎

**The first two values.** R_1 = 0 gives X(1) = P(1,0) = 1 + p P(1,1). If W(1) ≥ 1, then P(1,1) = 0 and X(1) = 1 < 1/q = H(1), so W(1) < 1, a contradiction. Hence, for every p,

(3.4) W(1) < 1, D(1,1) > 0, and idle is the unique optimal action at (1,1).

Next, R_2 = 0 gives X(2) = P(1,1) + P(2,0) ≥ P(2,0) = 1 + q P(1,0) + p P(2,1) ≥ 1 + q + p = 2 > 1/q, since P(1,0) ≥ 1 and P(2,1) ≥ C(2 − W(1)) = 1. So W(2) > 1, P(1,2) = 0 and P(1,1) = 1 − W(1). From W(1)/q = X(1) = 1 + p(1 − W(1)) we get W(1) = q(1+p)/(1+pq) and D(1,1) = p/(1+pq).

## 4. The equation with the linear part removed

For x ≥ −1 let ε(x) = H(x) − (x − L)/h. At integers k ≥ 0, ε(k) = (L/h) r^k, and ε is linear in between. So on [0,∞) ε is positive, strictly decreasing, convex, at most L/h, and tends to 0. For x ≥ 0, Lemma 1 reads q H(x+1) + p H(x−1) − H(x) = 1, and x ↦ (x−L)/h satisfies the same equation. So

(4.1) q ε(x+1) + p ε(x−1) = ε(x), x ≥ 0.

Let w be nondecreasing with w(0) = 0 and linear growth, let Z = H∘w, and let P_w be the function P built from w. By Lemma 1 at x = w(j), p H(w(j)−1) − H(w(j)) = 1 − q H(w(j)+1). Hence U_Z(j) − Z(j) = j + 1 + p H(w(j+1)) − q H(w(j)+1) − p P_w(j+1,0). Substitute H = (x−L)/h + ε; the constants cancel because 1 + L − q/h = 0. For j ≥ 1,

(4.2) U_Z(j) − Z(j) = j − [q w(j) − p w(j+1)]/h + p ε(w(j+1)) − q ε(w(j)+1) − p P_w(j+1,0).

For w = W the left side is 0, by (3.1). Multiplying by h/q = 1 − r,

W(j) = r W(j+1) + (1−r)[j − p P(j+1,0) + δ_j], δ_j = p ε(W(j+1)) − q ε(W(j)+1), |δ_j| ≤ L/h, δ_j → 0.

Since W has linear growth, iteration gives for j ≥ 1

(4.3) W(j) = (1−r) Σ_{m≥0} r^m [ j + m − p P(j+m+1,0) + δ_{j+m} ].

Note that (1−r) Σ_m m r^m = r/(1−r) = p/h.

## 5. The renewal function

For z ≥ 0 let T_n = S_n + z A_n, μ_z = q + pz and f_z(x) = E Σ_{n≥0} C(x − T_n).

**Lemma 4.** Let 0 ≤ z ≤ z₀ and c = max(1,z₀)/q. Then |f_z(x) − x/μ_z| ≤ c for x > 0, and f_z(x) = 0 for x ≤ 0. In particular f_z(x) ≥ x/μ_z − c for all real x.

*Proof.* Let x > 0 and ν = min{n : T_n ≥ x}. Terms with n ≥ ν vanish, so by Wald's identity f_z(x) ≤ E ν = E T_ν/μ_z ≤ (x + max(1,z₀))/μ_z. If x > 1, let ν' = min{n : T_n > x − 1}. Terms with n < ν' equal 1, so f_z(x) ≥ E ν' ≥ (x−1)/μ_z. If x ≤ 1, use f_z ≥ 0. Finally μ_z ≥ q. ∎

**Lemma 5.** Let z = s, f = f_s and g(x) = f(x) − max(x,0)/μ. Then
(i) g ≤ 0, and if s ≥ 1/2 then g ≥ −2st²;
(ii) g(x) → −st²/(2μ) = −pst/(2μ²) as x → ∞.

*Proof.* Write x⁺ = max(x,0). Conditioning on the first trial, f(x) = C(x) + q f(x−1) + p f(x−s). So g(x) = ζ(x) + q g(x−1) + p g(x−s) with

ζ(x) = C(x) − x⁺/μ + q (x−1)⁺/μ + p (x−s)⁺/μ.

As g = 0 on (−∞,0] and T_n ≥ sn, iteration gives g(x) = E Σ_{n≥0} ζ(x − T_n), with finitely many nonzero terms.

For x ≤ 0, ζ(x) = 0. For x ≥ 1, ζ(x) = 1 − [x − q(x−1) − p(x−s)]/μ = 1 − (q+ps)/μ = 0. On [0,s], ζ(x) = −x(1−μ)/μ = −t² x. On [s,1], ζ is linear, going from −st² to 0. So −st² ≤ ζ ≤ 0, ζ vanishes outside (0,1), and ∫ζ = −st²/2 (a triangle with base 1 and height st²).

(i) g ≤ 0 is clear. The terms with ζ(x−T_n) ≠ 0 have T_n in the open interval (x−1,x). The T_n increase by at least s at each step. If s ≥ 1/2, three of them would span at least 2s ≥ 1, which is impossible. So at most two terms are nonzero.

(ii) The steps of T_n are 1 (probability q) and s (probability p), with mean μ. If s is irrational, the step law is nonlattice, ζ is continuous with compact support, and the key renewal theorem gives g(x) → (1/μ)∫ζ. If s = a/b in lowest terms, the step law is lattice with span 1/b. The knots 0, s, 1 of ζ and all T_n are multiples of 1/b. So g is linear between consecutive multiples of 1/b, and it suffices to let x → ∞ through multiples of 1/b. There the lattice form of the theorem gives the limit (1/μ)(1/b) Σ_k ζ(k/b). The sum (1/b)Σ_k ζ(k/b) is the trapezoid rule for ζ on a grid containing all its knots, so it equals ∫ζ exactly. Finally t = p/μ gives st²/(2μ) = pst/(2μ²). ∎

So in both cases E Σ_n C(x − S_n − sA_n) = x/μ − pst/(2μ²) + o(1).

## 6. W(j) = sj + K + o(1)

**The slope map.** Let F(z) = 1 − p/(q+pz) = 1 − p/μ_z for z ≥ 0. F is increasing and concave, and F(0) = 1 − r > 0. Its fixed points solve pz² + hz − h = 0, which has exactly one positive root. By (0.1), p s² = h t, so z = s is that root. Hence F(z) < z for z > s and F(z) > z for 0 ≤ z < s.

**Upper bound W(j) ≤ sj + O(1).** Suppose W(j) ≤ zj + B for all j, where 0 ≤ z ≤ z₀ and B ≥ 0. Then P(x,0) ≥ f_z(x − B) ≥ (x−B)/μ_z − c for integers x ≥ 1, by Lemma 4. Insert this in (4.3):

W(j) ≤ j + p/h − (p/μ_z)(j + p/h + 1 − B) + pc + L/h ≤ F(z) j + rB + c',

where p/μ_z ≤ p/q = r was used and c' depends only on p and z₀. As H has slopes at least 1/q, W ≤ qX has linear growth. So we can start with some z₀ ≥ s and B₀ ≥ 0. Put z_{m+1} = F(z_m) and B_{m+1} = rB_m + c'. Then z_m decreases to s and B_m stays bounded, so W(j) ≤ sj + sup_m B_m.

**Lower bound W(j) ≥ sj − O(1).** Suppose W(j) ≥ zj − B, where 0 ≤ z ≤ s and B ≥ 0. Then P(x,0) ≤ f_z(x+B) ≤ (x+B)/μ_z + c, and (4.3) gives W(j) ≥ F(z) j − rB − c''. Start from z = B = 0 and iterate: z_m increases to s and B_m stays bounded.

**The constant.** Let β⁺ = limsup (W(j) − sj) and β⁻ = liminf (W(j) − sj). Both are finite. Fix η > 0 and J with W(a) ≤ w̃(a) := sa + β⁺ + η for all a ≥ J. For terms with A_n ≥ J, C(x − S_n − W(A_n)) ≥ C(x − S_n − w̃(A_n)). For terms with A_n < J the two values can differ only if |x − S_n| ≤ c₁, where c₁ depends on J but not on x. The expected number of such n is at most

Σ_{a<J} Σ_{k:|k−x|≤c₁} binom(k+a, a) q^k p^a → 0 as x → ∞.

So by Lemma 5, P(x,0) ≥ f(x − β⁺ − η) − o(1) = (x − β⁺ − η)/μ − st²/(2μ) − o(1). Insert this in (4.3), using p/μ = t and 1 − t = s:

W(j) ≤ sj + sp/h − t(1 − β⁺ − η) + st³/2 + o(1).

By (0.1), sp/h − t = t/s − t = t²/s, and t²/s + st³/2 = sK. So β⁺ ≤ sK + t(β⁺ + η). Let η → 0: sβ⁺ ≤ sK, so β⁺ ≤ K. The same argument with all inequalities reversed gives β⁻ ≥ K. Hence W(j) = sj + K + o(1). ∎

## 7. Average cost, reachability, and parts (a), (b), (c)

**Lemma 6.** The least long-run average of the busy-queue length is γ = p h v(1,0)/q, from every initial state. A stationary policy attains it if and only if it gives probability 0 to every non-optimal action at every state (i,j) with i ≥ 1.

*Proof.* Let ω(i,j) = v(i,j) − γ(i+j)/h. Since N/h = 1 + q(N−1)/h + p(N+1)/h for N ≥ 1, for i ≥ 1

ω(i,j) = i − γ + q ω(S(i,j)) + p min{ω(i+1,j), ω(i,j+1)}.

At (0,0) we have ω(0,0) = 0 = −γ + q ω(0,0) + p ω(1,0), because γ(1 + p/h) = γq/h = p v(1,0). For a given policy let Δ_u ≥ 0 be p times the conditional expected excess over the minimum, in terms of ω, of the action the policy would choose for an arrival at time u. Then for all T

E ω(x_T) − ω(x_0) + E ∫_0^T (i_u − γ) du = E ∫_0^T Δ_u du ≥ 0.

ω is polynomially bounded. All moments of the total population are bounded in time, since it is a walk with drift −h away from 0. So E ω(x_T)/T → 0, and the long-run average equals γ + limsup (1/T) E ∫_0^T Δ_u du ≥ γ. Equality holds if only optimal actions are used.

Conversely, let a stationary policy give positive probability to a non-optimal action at (i₀,j₀), i₀ ≥ 1. The state (0,0) is reached from every state and is positive recurrent. If (i₀,j₀) is reachable from (0,0), it is occupied for a positive long-run fraction of time, Δ is a positive constant there, and the average exceeds γ. The same holds if a non-optimal action has positive probability at any other reachable state. So suppose that the policy gives positive probability only to optimal actions at all states reachable from (0,0). We show that every (i,j) with i ≥ 1 is then reachable, which is a contradiction.

- (0,0) leads to (1,0). From (1,0) follow a path of arrivals only, with actions of positive probability. If j stayed constant from some point on, i would grow until i > W(j), where idle is the only optimal action. So j → ∞ along the path.
- Hence states (i',j') with j' arbitrarily large are reachable. Services lead from (i',j') to (1,j') and then to (j',0). So (n,0) is reachable for arbitrarily large n.
- Given (i,j), choose such an n > max(i, W(j)). For j' < j, n > W(j) > W(j'), so idle is used at (n,j'), and arrivals lead (n,0) → (n,1) → ... → (n,j). Then services lead to (i,j). ∎

The cost rate is d(i+j) + (c−d)i with c > d. The law of i+j does not depend on the policy, and its mean converges as time grows. So a policy minimizes long-run average cost if and only if it minimizes the long-run average of i, and Lemma 6 applies to the cost in the Theorem.

**Lemma 7.** Let s = a/b in lowest terms. Then b ≥ 2 and bK is not an integer.

*Proof.* 0 < s < 1 gives b ≥ 2. With t = (b−a)/b, K = (b−a)²/a² + (b−a)³/(2b³), so

2a²b²(bK) = 2b³(b−a)² + a²(b−a)³.

If bK were an integer, b would divide the left side, hence also a²(b−a)³ ≡ −a⁵ (mod b). This is impossible, as gcd(a,b) = 1 and b ≥ 2. ∎

**Part (a).** By §3, N(j) is the number of integers i ≥ 1 with i < W(j). So |N(j) − W(j)| ≤ 1 and N(j)/j → s. If N(j+u) = N(j) + v_0 for all large j, then N(j)/j → v_0/u, so s = v_0/u is rational. Conversely, let s = a/b in lowest terms. The numbers sj + K take finitely many values modulo 1, and none of them is 0, by Lemma 7. So their distance to the integers is bounded below. As W(j) − (sj+K) → 0, N(j) = ⌊sj + K⌋ for all large j, and then N(j+b) = N(j) + a. ∎

**Part (b).** Since W(j) − sj → K > 0, busy is uniquely optimal at all i ≤ sj when j is large. For each fixed j the fluid rule is non-optimal at only finitely many i, since for large i it chooses idle, which is optimal. At a state with sj < i < W(j) the fluid rule is wrong, whatever its actions on the line. So, for a suitable choice on the line, the fluid rule is optimal at all but finitely many states if and only if

(7.1) for all large j, no integer i satisfies sj < i < W(j).

(If (7.1) holds, choose busy on the line.) If s is irrational, the numbers sj are dense modulo 1. So for infinitely many j an integer lies in (sj, sj + K/2), and (7.1) fails. Let s = a/b in lowest terms. The numbers i − sj are multiples of 1/b, and the value 1/b occurs for infinitely many j. If 1/b < K, (7.1) fails. If 1/b > K, then W(j) < sj + 1/b for large j, and (7.1) holds. By Lemma 7, 1/b ≠ K. ∎

**Part (c), non-optimality.** Let an affine threshold policy with numbers A, B minimize long-run average cost. By Lemma 6 it uses only optimal actions, at every state.

*A > 0.* If A < 0, then for fixed j the policy is busy for all large i, where idle is uniquely optimal. If A = 0, then for each j ≠ B it uses one action at all i ≥ 1. But for large j busy is uniquely optimal at i = 1 and idle is uniquely optimal for large i.

So the policy is busy if i < αj + β and idle if i > αj + β, where α = 1/A > 0 and β = −B/A. For large j both αj + β and W(j) are positive. If they differed by more than 1, there would be an integer i ≥ 1 strictly between them, where the policy is wrong. So |αj + β − W(j)| ≤ 1 for large j, and α = s. By (3.4) idle is the unique optimal action at (1,1), so 1 ≥ s + β. That is,

(7.2) β ≤ t, and if β = t then (1,1) lies on the line and the policy is idle there with probability 1.

Now let K > t. We use the following:

(∗) If β < x < K, then x = i − sj is impossible for integers i ≥ 1 and arbitrarily large j.

Indeed, at such a state the policy is idle, while i = sj + x < W(j) for large j, so busy is uniquely optimal.

- *s irrational.* β ≤ t < K. Choose a compact interval inside (β,K). The values i − sj hit it for infinitely many j, and the argument for (∗) applies uniformly on the interval. This is a contradiction.
- *s = a/b in lowest terms.* Every multiple of 1/b equals i − sj for infinitely many j. As t = (b−a)/b is such a multiple, β < t contradicts (∗). So β = t. If K > t + 1/b, then x = t + 1/b contradicts (∗).
- *s = a/b, uniform tie rule.* Again β = t. All states (1+am, 1+bm), m ≥ 0, lie on the line i − sj = t. At m = 0 the policy is idle with probability 1, by (7.2). For large m busy is uniquely optimal, since W(j) − i → K − t > 0 along these states. So the tie rule is not uniform, a contradiction.

This proves both non-optimality statements for K > t.

**Part (c), the threshold.** K > t is equivalent to t/(1−t)² + t²/2 > 1. The left side is continuous and strictly increasing from 0 to ∞ on (0,1), so it equals 1 at a unique τ. It is below 1 at 0.36988 and above 1 at 0.36989 (the external script), so τ ≈ 0.3699. As p = t/(1+t²) is strictly increasing on (0,1), K > t holds exactly when p > p\* = τ/(1+τ²), and 0.32536 < p\* < 0.32538, so p\* ≈ 0.3254. The two loads in part (c) with t < K < t + 1/b are treated in §9.

## 8. Bounds for every j, and part (d)

Let j ≥ 1, and suppose w(j) = sj + κ and w(j+1) = s(j+1) + κ with 0 ≤ κ ≤ j + 1. Define ρ_j by P_w(j+1,0) = f(j+1−κ) + ρ_j, and put b(y) = q ε(y) − p ε(y−t). In (4.2) use f(x) = x/μ + g(x), p/μ = t and ps/h = t/s. The coefficient of j is 1 − s − t = 0, and the constants are t/s − κ − t + tκ = t²/s − sκ. So

(8.1) U_Z(j) − Z(j) = t²/s − sκ − b(sj+κ+1) − p g(j+1−κ) − p ρ_j.

**Lemma 8.** For y ≥ 1, b(y) ≥ 0 and b is nonincreasing.

*Proof.* From ε(k) = r ε(k−1) at integers k ≥ 1 and linearity in between, p ε(y−1) = q ε(y) for y ≥ 1. As ε is decreasing, p ε(y−t) ≤ p ε(y−1) = q ε(y). Where the derivatives exist, convexity gives |ε'(y−t)| ≤ |ε'(y−1)| = |ε'(y)|/r. So b'(y) = −q|ε'(y)| + p|ε'(y−t)| ≤ 0. ∎

**Proposition 9.** If s ≥ 1/2, then W(j) ≤ sj + κ for all j ≥ 0, with κ = t²/s² + 2pt².

*Proof.* Take w(0) = 0 and w(j) = sj + κ for j ≥ 1. Since w(a) ≤ sa + κ for all a ≥ 0, ρ_j ≥ 0. As t ≤ 1/2 ≤ s and p < 1/2, κ < 2 ≤ j + 1. By (8.1), Lemma 8 and Lemma 5(i), U_Z(j) − Z(j) ≤ t²/s − sκ + 2pst² = 0 for j ≥ 1. Apply Lemma 3(i). ∎

**Proposition 10.** If s ≥ 2/3, then 0 < W(j) − sj < 3t² for all j ≥ 1.

*Proof.* Now 0 < t ≤ 1/3, and p = t/(1+t²) ≤ 3/10. *Upper bound:* in Proposition 9, κ = t²(1/s² + 2p) ≤ t²(9/4 + 3/5) < 3t².

*Lower bound:* take w(j) = sj for all j ≥ 0. Then κ = 0 and ρ_j = 0. As g ≤ 0 and b is nonincreasing, (8.1) gives U_Z(j) − Z(j) ≥ t²/s − b(1+s) for j ≥ 1. The points 1+s and 1+s−t = 1+(s−t) lie in [1,2], where ε(1+y) = (L/h) r (1 − y(1−r)) for 0 ≤ y ≤ 1. Using q(1−r) = h,

b(1+s) = (Lr/h)[h − (1−r)(qs − p(s−t))] = L r [t + r(s−t)].

As L = t/s², the inequality b(1+s) < t²/s is equivalent to r t + r²(s−t) < st. We have s + t² = 1 − t + t² ≥ 7/9, so r = t/(s+t²) ≤ 9t/7 ≤ 3/7. In particular r² ≤ (81/49)t² ≤ (27/49)t < (2/3)t ≤ st. Also t(s−t) = t(1−2t) ≤ 1/8. Divide by t: it is enough that

r + t(s−t)/(s+t²)² ≤ 3/7 + (1/8)(81/49) = 249/392 < 2/3 ≤ s,

which is true. So U_Z(j) > Z(j) for all j ≥ 1, and Lemma 3(ii) gives W(j) > sj. ∎

**Part (d).** Let s = 1 − k/b with integers k ≥ 1 and b ≥ 3k². Then t = k/b ≤ 1/(3k) ≤ 1/3, and 3t² = 3k²/b² ≤ 1/b. Let i ≥ 1. If j = 0, the rule chooses idle, which is optimal as W(0) = 0. Let j ≥ 1. If i ≤ sj, then i < W(j), and busy is optimal. If i > sj, then i − sj is a positive multiple of 1/b, so i ≥ sj + 1/b ≥ sj + 3t² > W(j), and idle is optimal. So the fluid rule with busy on its line takes an optimal action at every state, and by Lemma 6 it minimizes long-run average cost. The smallest case is k = 1, b = 3, that is t = 1/3 and p = 3/10, where 3t² = 1/b holds with equality; the strict inequality W(j) < sj + 3t² still suffices.

For p = m/(m²+1) with m ≥ 2 we have t = 1/m. If m ≥ 3, take k = 1 and b = m ≥ 3; the fluid rule is an affine threshold policy with A = 1/s, B = 0. If m = 2, then s = t = 1/2, b = 2 and K = 1 + 1/16 = 17/16 > 1 = t + 1/b, so by part (c) no affine threshold policy minimizes long-run average cost. ∎

## 9. The two loads with t < K < t + 1/b

### 9.1. p = 10/29

Here t = 2/5, s = 3/5, b = 5 and K = 4/9 + 4/125 = 0.4764..., so 2/5 < K < 3/5.

*Upper bound for every j.* Proposition 9 gives W(j) ≤ 3j/5 + κ with κ = 4/9 + 2·(10/29)·(4/25) = 724/1305 = 0.5547... < 3/5.

*Lower bound for every j.* Let w(0), w(1), w(2), w(3) = 0, 3/5, 13/10, 2 and w(j) = (3j+1)/5 for j ≥ 4 (this also holds at j = 3). We show U_Z(j) > Z(j) for all j ≥ 1. Then W ≥ w by Lemma 3(ii).

- For j = 1, 2, 3 this is a finite rational calculation, since only the finitely many pairs (S_n, A_n) with S_n ≤ j and w(A_n) < j+1 contribute to P_w(j+1,0). The values of U_Z(j) − Z(j) are 0.0708..., 0.0940... and 0.0129..., all positive (the external script, exact rationals).
- For j ≥ 4 use (8.1) with κ = 1/5. We have w(a) = sa + κ except at a = 0, 1, 2, where w(a) is smaller by 1/5, 1/5 and 1/10. Consider ρ_j with x = j + 1. A term with a arrivals and k services contributes C(x−k−w(a)) − C(x−k−sa−1/5). This is nonzero only for k = j when a = 0 or a = 1, with value 1/5, and for k = j−1 when a = 2, with value 1/10. So

 ρ_j = q^j/5 + (j+1) p q^j/5 + j(j+1) p² q^{j−1}/20.

 Each term is nonincreasing for j ≥ 4, because the ratios of successive terms are at most q(j+2)/j ≤ (19/29)(3/2) = 57/58 < 1. With g ≤ 0 and Lemma 8, for j ≥ 4

 U_Z(j) − Z(j) ≥ t²/s − s/5 − b(18/5) − p ρ_4 = 0.0186... > 0 (the external script, exact rationals).

*The policy.* It is busy if 5i < 3j+2, idle if 5i > 3j+2, and optimal by definition if 5i = 3j+2. Let i ≥ 1.

- If 5i > 3j+2, then i ≥ 3j/5 + 3/5 > W(j), so idle is optimal.
- If 5i < 3j+2, then 5i ≤ 3j+1 and j ≥ 2. For j = 2, i = 1 < 13/10 ≤ W(2). For j ≥ 3, i ≤ (3j+1)/5 = w(j) ≤ W(j). So busy is optimal.

This covers all residues of j modulo 5. The policy uses only optimal actions, so by Lemma 6 it minimizes long-run average cost. It is an affine threshold policy with A = 5/3 and B = −2/3.

### 9.2. p = 270/829

Here t = 10/27, s = 17/27, b = 27 and K = 100/289 + 500/19683 = 0.37142..., while t = 0.37037... and t + 1/27 = 0.40740.... So t < K < t + 1/b.

*Upper bound.* Let w(0) = 0, w(j) = 17j/27 + d_j/400 for 1 ≤ j ≤ 14, where

(d_1, ..., d_14) = (45, 75, 97, 109, 117, 123, 127, 130, 133, 135, 138, 141, 146, 156),

and w(j) = 17j/27 + 11/25 for j ≥ 15. Then w is increasing, and w(a) ≤ sa + 11/25 for all a ≥ 0.

- For 1 ≤ j ≤ 14, exact rational arithmetic gives U_Z(j) − Z(j) < 0 (the external script; the largest value is below −0.004).
- For j ≥ 15 use (8.1) with κ = 11/25. Here ρ_j ≥ 0, b ≥ 0 and s ≥ 1/2, so U_Z(j) − Z(j) ≤ t²/s − sκ + 2pst². This is negative because t²/s² + 2pt² = 0.4353... < 11/25.

By Lemma 3(i), W ≤ w. So W(9) ≤ 17/3 + 133/400 = 7199/1200 < 6. Hence D(6,9) > 0, and idle is the unique optimal action at (6,9).

*No affine threshold policy is optimal.* Suppose one minimizes long-run average cost. Since K > t, §7(c) shows that its line is i = sj + t, that is, 27i = 17j + 10. At (6,9), 27·6 = 162 < 163 = 17·9 + 10, so the policy is busy there. By Lemma 6 this is a contradiction. The state (6,9) is not on the line, so the actions on the line do not matter.

(In terms of intercepts: idle at (6,9) forces β ≤ 6 − 17/3 = 1/3, while the asymptotic formula forces β ≥ 10/27.)

This completes the proof of the Theorem. ∎

## 10. Edge cases

- *j = 0.* W(0) = 0, so idle is the unique optimal action at (i,0) for every i ≥ 1.
- *(0,0).* Both actions lead to (1,0), so they coincide, and the state plays no role in the comparison of policies.
- *m = 2, p = 2/5.* K = 17/16 > 1 = t + 1/b, as used in part (d).
- *p = 1/2 is excluded.* There h = 0, so H and L are undefined and the total population is not positive recurrent.
- *c = d is excluded.* There the cost rate is a multiple of i + j, every policy has the same cost, and the non-optimality statements fail.

## 11. Finite checks (supporting evidence, not part of the proof)

The external script computes certified lower and upper bounds for v on total population up to 300, using 0 ≤ v(i,j) ≤ n²/(2h) + n/(2h²), n = i + j, at the truncation boundary. A sparse linear solve proposes each bound. One value-iteration sweep with outward rounding then certifies it: a function that the sweep does not lower is a lower bound, and one that it does not raise is an upper bound. The loads are p = 1/5, 4/17, 3/10, 2/5, 3/7, 9/20, 10/29 and 270/829.

- At each load the sign of D(i,j) is certified at all 5050 states with i ≥ 1 and i + j ≤ 100. No state contradicts the switching structure.
- The values D(1,1) = p/(1+pq) and W(1) = q(1+p)/(1+pq) lie inside the certified bounds at all eight loads.
- At p = 3/10 and p = 4/17 no certified sign contradicts part (d).
- At p = 10/29, D(1,1) > 0, D(4,6) > 0, D(7,11) < 0 and D(2,3) < 0 are certified, and no strict wrong action occurs off the line 5i = 3j + 2.
- At p = 270/829, D(6,9) > 0 is certified.

Diagnostic comparison of W(100) − 100s with K:

| p | W(100) − 100s | K |
|---|---|---|
| 1/5 | 0.0735 | 0.0741 |
| 4/17 | 0.1178 | 0.1189 |
| 3/10 | 0.2653 | 0.2685 |
| 2/5 | 1.0344 | 1.0625 |
| 3/7 | 1.7148 | 1.7878 |
| 9/20 | 2.7491 | 2.9437 |
| 10/29 | 0.4690 | 0.4764 |
| 270/829 | 0.3663 | 0.3714 |

## 12. Finite computation of D and of the displacement

This section makes precise what a finite computation can say about D(i,j) and about the displacement W(j) − sj. The proof of the Theorem does not use it.

A load p in (0, 1/2) is *effectively given* if a procedure returns, for every rational δ > 0, a rational number at distance less than δ from p. Taking δ small enough, one then finds a rational p₂ with p < p₂ < 1/2.

**Finite horizons.** Let v_0 = 0 at all states, v_n(0,0) = 0, and for i ≥ 1

v_{n+1}(i,j) = i + q v_n(S(i,j)) + p min{v_n(i+1,j), v_n(i,j+1)}.

**Lemma 11.** Let 0 < p ≤ p₂ < 1/2, a = ((1−p₂)/p₂)^{1/2} > 1 and θ = 2(p₂(1−p₂))^{1/2} < 1. Then for N = i + j

0 ≤ v(i,j) − v_n(i,j) ≤ a^N Σ_{m≥n} (N+m) θ^m = a^N θ^n [(N+n)/(1−θ) + θ/(1−θ)²].

*Proof.* By induction on n, v_n is the least expected value of Σ_{m<min(τ_0,n)} i_m over all policies. So v_n ≤ v. Follow a policy that attains v_n for n events and any policy afterwards. With Z_m the total population after m events, its cost is at most v_n(i,j) + Σ_{m≥n} E[Z_m; τ_0 > m], and Z_m ≤ N + m. While Z_m > 0, the conditional mean of a^{Z_{m+1}} is (pa + q/a) a^{Z_m}. Here pa + q/a = 1/a + p(a − 1/a) is increasing in p and equals θ at p = p₂. Hence P(τ_0 > m) ≤ E[a^{Z_m}; τ_0 > m] ≤ a^N θ^m. ∎

**Enclosures.** Let p be effectively given. The number v_n(i,j) is obtained from p by finitely many additions, multiplications and minima. So interval arithmetic with rational endpoints encloses it as narrowly as desired. By Lemma 11 the same is true of v(i,j), hence of D(i,j) and of X(j) = v(j+1,0) − v(1,j). For rational x ≥ 0, H(x) is an explicit rational expression in p with denominators q and h ≥ 1 − 2p₂ > 0, so it can be enclosed too. By Lemma 1 the slopes of H lie in [1/q, 1/h), so |H(x) − X(j)| ≤ δ implies |x − W(j)| ≤ δ. Since H(x) ≥ x, such an x is found on a fine enough rational grid in [0, X(j) + 1]. So W(j) can be enclosed as narrowly as desired. The numbers t, s and K are explicit continuous functions of p, so the same holds for the displacement W(j) − sj and for its difference from K.

If D(i,j) ≠ 0, an enclosure of width less than |D(i,j)| excludes 0 and certifies the sign, and with it the unique optimal action at (i,j). In the same way a strict inequality between W(j) − sj and K is certified by a narrow enough enclosure. If D(i,j) = 0, or if W(j) − sj = K, every enclosure of the difference contains 0, and these bounds leave the comparison unresolved.

**Ties occur.** There is a load p₀ in (3/10, 2/5) with D(2,3) = 0 at p₀ and D(2,3) < 0 at every load in [3/10, p₀).

*Proof.* At p = 3/10 we have s = 2/3, and Proposition 10 gives W(3) > 3s = 2. So D(2,3) < 0.

At p = 2/5 we show W(3) < 2, so that D(2,3) > 0. Here q = 3/5, H(1) = 5/3 and H(2) = 40/9. By §3, W(1) < 1 < W(2) and P(1,1) = p/(1+pq) = 10/31. Suppose W(3) ≥ 2. Then P(1,2) = P(2,3) = 0. Put x = C(2 − W(2)). The recursion P(i,j) = C(i − W(j)) + q P(i−1,j) + p P(i,j+1) gives in turn

P(1,0) = 35/31, P(2,2) = x, P(2,1) = 37/31 + 2x/5, P(2,0) = 334/155 + 4x/25.

From R_2 = 0, X(2) = P(1,1) + P(2,0) = 384/155 + 4x/25. As x ≤ 1, this is below 40/9 = H(2). So W(2) < 2, x = 2 − W(2), and X(2) = H(W(2)) = 40/9 − 25x/9. Comparing the two expressions gives x = 13720/20491 < 0.67. Hence P(2,1) < 1.4616 and P(2,0) < 2.2621. In P(3,3) only terms with S_n = 0 are nonzero, because W(j) ≥ 2 for j ≥ 3. So P(3,3) ≤ 1/q = 5/3, and the recursion gives

P(3,2) ≤ 1 + 3x/5 + 2/3 < 2.0687, P(3,1) = 1 + (3/5) P(2,1) + (2/5) P(3,2) < 2.7045, P(3,0) = 1 + (3/5) P(2,0) + (2/5) P(3,1) < 3.4391.

Also Y(1,2) = H(W(2) − 1) = (5/3)(1 − x) > 0.55. From R_3 = 0,

X(3) = D(1,2) + D(2,1) + D(3,0) = −Y(1,2) + P(2,1) + P(3,0) < −0.55 + 1.4616 + 3.4391 = 4.3507 < 40/9 = H(2).

So W(3) < 2, a contradiction.

Finally, each v_n(i,j) is continuous in p. By Lemma 11 with p₂ = 2/5, v_n(i,j) → v(i,j) uniformly for p in [3/10, 2/5]. So D(2,3) is continuous in p on this interval. It is negative at the left end and positive at the right end. Let p₀ be its smallest zero there. ∎

Consequently no procedure that reads finitely many rational approximations of p returns the correct sign (negative, zero or positive) of D(2,3) at every load. Suppose that it stops at p₀. The approximations of p₀ that it has read are at distances strictly less than the prescribed δ's, so they are also admissible for every p < p₀ close enough to p₀. There the procedure can receive the same data and gives the same answer, although D(2,3) is 0 at p₀ and negative at p.
