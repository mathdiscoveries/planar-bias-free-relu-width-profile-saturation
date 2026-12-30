# Exact Width-Profile Classification and Sharp Narrow-Width Bounds for Planar Bias-Free ReLU Sector Saturation

This file contains only definitions and mathematical claims. No proofs.

## 1. Setting and Definitions

1. **Fixed First Layer (Pairwise Non-Parallel Rows).** Fix an integer $n_1 \ge 1$, strictly increasing real numbers $t_1 < t_2 < \dots < t_{n_1}$, and a sign vector $s = (s_1, \dots, s_{n_1}) \in \{+1, -1\}^{n_1}$. Define $h_1 : \mathbb{R}^2 \to \mathbb{R}^{n_1}$ coordinatewise by
   $$h_1(x, y)_i = \max\big(0,\, s_i(y - t_i x)\big), \qquad i = 1, \dots, n_1.$$
   Because $t_1 < \dots < t_{n_1}$ are distinct, the $n_1$ first-layer row vectors $s_i(-t_i, 1) \in \mathbb{R}^2$ are pairwise non-parallel. (Any general first layer $W_1 \in \mathbb{R}^{n_1 \times 2}$ with nonzero, pairwise non-parallel rows reduces to this canonical form up to a rotation of $\mathbb{R}^2$, a permutation of the first-layer neurons, and positive rescaling of the first-layer rows, with the permutation and positive rescaling absorbed into the columns of $W_2$. Conversely, if any row of $W_1$ is zero or any two rows are parallel or antiparallel, then saturation of $2 n_1 \prod_{j=2}^L (n_j + 1)$ is impossible for every $L \ge 2$: when $\operatorname{rank}(W_1) \le 1$, one has $N(c^T h_L) \le 2 < 4 \le 2 n_1 \prod_{j=2}^L (n_j + 1)$, and when $\operatorname{rank}(W_1) = 2$ with a zero row or a parallel/antiparallel pair, $h_1$ has at most $2(n_1 - 1)$ distinct break rays and $N(c^T h_L) \le 2(n_1 - 1)\prod_{j=2}^L (n_j + 1) < 2 n_1 \prod_{j=2}^L (n_j + 1)$.)

2. **First-Layer Rays.** Set $r_k = (1, t_k)$ and $r_{n_1 + k} = -(1, t_k)$ for $k = 1, \dots, n_1$, and extend cyclically by $r_{k + 2n_1} = r_k$ for all $k \in \mathbb{Z}$.

3. **Antiperiodic Sign Extension, Marks, and Even-Distance Count $E(s)$.** With the first-layer neurons ordered by strictly increasing slopes $t_1 < \dots < t_{n_1}$, extend $s$ to all $i \in \mathbb{Z}$ by $s_{i + n_1} = -s_i$. A residue class $i \pmod{n_1}$ is a *mark* if $s_i \ne s_{i+1}$. (Because $s_{n_1 + 1} = -s_1$, the number $m$ of marks modulo $n_1$ is odd and satisfies $1 \le m \le n_1$.) Ordering the marks cyclically modulo $n_1$, the *distance* (or *gap*) from a mark $i$ to the next mark $i'$ is the unique integer $d \in \{1, \dots, n_1\}$ with $i' \equiv i + d \pmod{n_1}$ (taking $d = n_1$ when $m = 1$). The $m$ cyclic distances sum to $n_1$; let $E(s)$ denote the number of these cyclic distances that are even.

4. **Arbitrary-Width Deep Bias-Free ReLU Networks ($L \ge 2$).** Fix an integer depth $L \ge 2$ and a width profile $(n_1, n_2, \dots, n_L) \in \mathbb{Z}_{\ge 1}^L$. For real weight matrices $W_j \in \mathbb{R}^{n_j \times n_{j-1}}$ ($2 \le j \le L$) and a readout vector $c \in \mathbb{R}^{n_L}$, define $h_2, \dots, h_L$ recursively by
   $$h_j(x, y) = \operatorname{ReLU}\big(W_j h_{j-1}(x, y)\big), \qquad 2 \le j \le L,$$
   where $\operatorname{ReLU}(z)_i = \max(0, z_i)$ acts coordinatewise with no biases. The network output is $f = c^T h_L : \mathbb{R}^2 \to \mathbb{R}$, which is continuous and positively homogeneous of degree $1$. Throughout, *attainment* of a sector-count bound for a fixed first layer means that there exist real matrices $W_2, \dots, W_L$ (of the specified dimensions, unconstrained in rank) and a readout vector $c \in \mathbb{R}^{n_L}$ achieving equality.
   *(Depth-$1$ remark: At $L = 1$, $f = c^T h_1$ already attains $N(c^T h_1) = 2 n_1$ for every $n_1 \ge 1$, every $t_1 < \dots < t_{n_1}$, every sign pattern $s \in \{+1, -1\}^{n_1}$, and every readout $c \in \mathbb{R}^{n_1}$ with all $c_i \ne 0$; the parity and sign-gap conditions arise strictly at depth $L \ge 2$.)*

5. **Linear-Sector Count $N(f)$.** Let $S^1 = \{(x, y) \in \mathbb{R}^2 : x^2 + y^2 = 1\}$. A point $p \in S^1$ is a *break point* of $f$ if there does not exist an open arc $U \subset S^1$ containing $p$ and a linear form $\ell : \mathbb{R}^2 \to \mathbb{R}$ such that $f = \ell$ on $U$. Define $N(f)$ to be the number of break points of $f$ if at least one break point exists, and $N(f) = 1$ otherwise. Equivalently, $N(f)$ is the number of maximal connected angular intervals on $S^1$ on which $f$ agrees with a single linear form, merging adjacent intervals with the same linear form cyclically around $S^1$.

6. **Norms and Conventions.** For integers $a, b \ge 1$ and a matrix $M \in \mathbb{R}^{a \times b}$, write $\|M\|_{\max} = \max_{1 \le i \le a,\, 1 \le j \le b} |M_{ij}|$; for a vector $u \in \mathbb{R}^a$, write $\|u\|_\infty = \max_{1 \le i \le a} |u_i|$, $\|u\|_1 = \sum_{i=1}^a |u_i|$, and $|u| = (|u_1|, \dots, |u_a|)^T$. Empty products are taken equal to $1$. In all robustness statements below, the perturbation radius $\epsilon > 0$ is existential, and perturbed matrices $W_j$ vary independently in the full ambient space $\mathbb{R}^{n_j \times n_{j-1}}$ with **no rank constraint** (only the center matrices are constrained in rank).

---

## 2. Theorem 1: Exact Width-Profile Classification and All-Depth Tied Bottleneck Saturation

Fix any depth $L \ge 2$ and any fixed first layer $(n_1, t_1 < \dots < t_{n_1}, s)$ with $n_1 \ge 1$.

**(I) Universal Sector Bound.** For every depth $L \ge 2$, every width profile $(n_1, n_2, \dots, n_L) \in \mathbb{Z}_{\ge 1}^L$, all real matrices $W_j \in \mathbb{R}^{n_j \times n_{j-1}}$ ($2 \le j \le L$), and every $c \in \mathbb{R}^{n_L}$,
$$N(c^T h_L) \le 2 n_1 \prod_{j=2}^L (n_j + 1).$$

**(II) Exact Fixed-First-Layer Width-Profile Classification ($L \ge 2$).** Fix any depth $L \ge 2$, any width profile $(n_1, n_2, \dots, n_L) \in \mathbb{Z}_{\ge 1}^L$, and any fixed first layer $(n_1, t_1 < \dots < t_{n_1}, s)$ with pairwise non-parallel rows. The following three conditions are equivalent:

- **(W) Combinatorial and Width-Threshold Criterion:**
  1. $n_1$ is even and $E(s) \ge 3$ (which forces $n_1 \ge 6$);
  2. $n_j \ge 4$ for every intermediate hidden layer $2 \le j \le L - 1$ (this condition is empty when $L = 2$; **no parity restriction**);
  3. $n_L \ge 2$ for the final hidden layer (**no parity restriction**).
- **(U) Unconstrained Saturation:** There exist real matrices $W_j \in \mathbb{R}^{n_j \times n_{j-1}}$ ($2 \le j \le L$, unconstrained in rank) and $c \in \mathbb{R}^{n_L}$ such that
  $$N(c^T h_L) = 2 n_1 \prod_{j=2}^L (n_j + 1).$$
- **(R) Robust Ambient Neighborhood Saturation around Rank-Two Centers:** There exist real center matrices $W_j^* \in \mathbb{R}^{n_j \times n_{j-1}}$ each of **rank exactly $2$** ($2 \le j \le L$), a readout vector $c^* \in \mathbb{R}^{n_L}$, and an existential radius $\epsilon > 0$ such that for every independent choice of $W_j \in \mathbb{R}^{n_j \times n_{j-1}}$ (unconstrained in rank) with $\|W_j - W_j^*\|_{\max} < \epsilon$ ($2 \le j \le L$) and every $c \in \mathbb{R}^{n_L}$ with $\|c - c^*\|_\infty < \epsilon$,
  $$N(c^T h_L) = 2 n_1 \prod_{j=2}^L (n_j + 1).$$

**Corollary 1 (Widths-Only Classification, $L \ge 2$).** Fix any depth $L \ge 2$ and any width profile $(n_1, n_2, \dots, n_L) \in \mathbb{Z}_{\ge 1}^L$. There exists a bias-free planar ReLU network of this width profile (with pairwise non-parallel first-layer rows) attaining $N(c^T h_L) = 2 n_1 \prod_{j=2}^L (n_j + 1)$ if and only if:
1. $n_1$ is even and $n_1 \ge 6$;
2. $n_j \ge 4$ for every $2 \le j \le L - 1$ (empty when $L = 2$);
3. $n_L \ge 2$.
Moreover, for even $n_1$, the count $E(s)$ is always odd, so failure of $E(s) \ge 3$ means precisely $E(s) = 1$; at the minimum admissible first-layer width $n_1 = 6$, the cyclic gap tuple $(2, 2, 2)$ is the unique choice achieving $E(s) \ge 3$.

**(III) All-Depth Uniform-Radius Recurrent-Layer Tying ($L \ge 2$).** Fix any first layer $(n_1, t_1 < \dots < t_{n_1}, s)$ with $n_1 \ge 1$.
1. **Entry Matrix plus Single Recurrent Matrix (Even or Odd Recurrent Width $w \ge 4$):** Fix any recurrent width $w \ge 4$ (**even or odd**, independent of $n_1$). Consider networks of depth $L \ge 2$ in which layers $2, \dots, L$ all have width $w$ (so the entry matrix is $W_2 \in \mathbb{R}^{w \times n_1}$ and each recurrent matrix is $W_j \in \mathbb{R}^{w \times w}$ for $3 \le j \le L$). Then $n_1$ is even and $E(s) \ge 3$ if and only if there exist a rank-two entry center $W_{\mathrm{in}} \in \mathbb{R}^{w \times n_1}$, a **single** rank-two recurrent center $W_{\mathrm{rec}} \in \mathbb{R}^{w \times w}$, a readout vector $v_w \in \mathbb{R}^w$, and a single **depth-independent** existential radius $\epsilon > 0$ (depending only on $(n_1, t, s, w)$ and not on $L$) such that for **every** integer $L \ge 2$, every independent choice of $W_2 \in \mathbb{R}^{w \times n_1}$ (unconstrained in rank) with $\|W_2 - W_{\mathrm{in}}\|_{\max} < \epsilon$, every independent choice of $W_3, \dots, W_L \in \mathbb{R}^{w \times w}$ (unconstrained in rank) with $\|W_j - W_{\mathrm{rec}}\|_{\max} < \epsilon$ for each $3 \le j \le L$, and every $c \in \mathbb{R}^w$ with $\|c - v_w\|_\infty < \epsilon$,
   $$N(c^T h_L) = 2 n_1 (w + 1)^{L - 1}.$$
2. **Full Single-Matrix Tying (Specialization $W_{\mathrm{in}} = W_{\mathrm{rec}}$):** If one single matrix $W \in \mathbb{R}^{w \times w}$ must also serve as the entry matrix $W_2$, then dimension compatibility forces $w = n_1$; if, moreover, for some $L \ge 2$ and some readout $c \in \mathbb{R}^{n_1}$ the network with $W_2 = \dots = W_L = W$ attains $N(c^T h_L) = 2 n_1 (n_1 + 1)^{L - 1}$, then $w$ must be even with $w \ge 6$ and $E(s) \ge 3$. Conversely, whenever $n_1$ is even with $E(s) \ge 3$ and $w = n_1$, there exist a single matrix $W_{\mathrm{in}} = W_{\mathrm{rec}} = W \in \mathbb{R}^{n_1 \times n_1}$ (of rank exactly $2$), a single readout vector $v_1 \in \mathbb{R}^{n_1}$, and a single depth-independent existential radius $\epsilon > 0$ (none of them depending on $L$) such that for every $L \ge 2$, every independent choice of $W_2, \dots, W_L \in \mathbb{R}^{n_1 \times n_1}$ (unconstrained in rank) with $\|W_j - W\|_{\max} < \epsilon$ ($2 \le j \le L$), and every $c \in \mathbb{R}^{n_1}$ with $\|c - v_1\|_\infty < \epsilon$, one has $N(c^T h_L) = 2 n_1 (n_1 + 1)^{L - 1}$.
3. **Recurrent-Layer Tying with Arbitrary Final Width $n_{\mathrm{out}} \ge 2$:** Fix any recurrent width $w \ge 4$ (**even or odd**) and any final width $n_{\mathrm{out}} \ge 2$ (**even or odd**). Consider networks of depth $L \ge 3$ with width profile $(n_1, w, \dots, w, n_{\mathrm{out}})$ (layers $2, \dots, L - 1$ have width $w$ and layer $L$ has width $n_{\mathrm{out}}$). Then $n_1$ is even and $E(s) \ge 3$ if and only if there exist rank-two center matrices $W_{\mathrm{in}} \in \mathbb{R}^{w \times n_1}$, $W_{\mathrm{rec}} \in \mathbb{R}^{w \times w}$, $W_{\mathrm{out}} \in \mathbb{R}^{n_{\mathrm{out}} \times w}$, a readout vector $c^* \in \mathbb{R}^{n_{\mathrm{out}}}$, and a single **depth-independent** existential radius $\epsilon > 0$ such that for **every** integer $L \ge 3$, every independent choice of $W_2 \in \mathbb{R}^{w \times n_1}$ with $\|W_2 - W_{\mathrm{in}}\|_{\max} < \epsilon$, $W_3, \dots, W_{L-1} \in \mathbb{R}^{w \times w}$ with $\|W_j - W_{\mathrm{rec}}\|_{\max} < \epsilon$ ($3 \le j \le L - 1$), $W_L \in \mathbb{R}^{n_{\mathrm{out}} \times w}$ with $\|W_L - W_{\mathrm{out}}\|_{\max} < \epsilon$ (all unconstrained in rank), and $c \in \mathbb{R}^{n_{\mathrm{out}}}$ with $\|c - c^*\|_\infty < \epsilon$,
   $$N(c^T h_L) = 2 n_1 (w + 1)^{L - 2} (n_{\mathrm{out}} + 1).$$

**(IV) Layerwise Rank-One Barrier.** For any depth $L \ge 2$, any width profile $(n_1, \dots, n_L) \in \mathbb{Z}_{\ge 1}^L$, and any layer $j \in \{2, \dots, L\}$, if $\operatorname{rank}(W_j) \le 1$, then
$$N(c^T h_L) \le 4 n_1 \prod_{\substack{2 \le r \le L \\ r \ne j}} (n_r + 1).$$
In particular, whenever $n_j \ge 2$, saturation requires $\operatorname{rank}(W_j) \ge 2$; and whenever saturation is possible for the given first layer and widths, that is, whenever **(W)** holds, rank $2$ is the minimum rank of $W_j$ among saturating networks.

---

## 3. Theorem 2: Convexity-Decomposition Barrier and Exact Sharp Narrow-Width Bounds

Fix any fixed first layer $(n_1, t_1 < \dots < t_{n_1}, s)$ with $n_1 \ge 1$, any depth $L \ge 2$, and any width profile $(n_1, n_2, \dots, n_L) \in \mathbb{Z}_{\ge 1}^L$.

**(I) Local Convexity-Decomposition Barrier.** Let $I \subset S^1$ be any closed arc of positive angular length $< \pi$, let $\ell_1, \dots, \ell_m : \mathbb{R}^2 \to \mathbb{R}$ be linear forms with $m \in \{1, 2, 3\}$, and let $f(z) = \sum_{i=1}^m w_i \max(0, \ell_i(z))$ for any $w \in \mathbb{R}^m$.
1. On any finite partition of $I$ into closed sub-arcs on each of which every $\ell_i$ has constant weak sign, at most $m - 1$ sub-arcs have strictly opposite signs of $f$ at their two endpoints.
2. More strongly, when $m = 3$, there do not exist four points $p_1, p_2, p_3, p_4 \in I$ in strict angular order along $I$ at which $f$ takes strictly alternating signs $\tau, -\tau, \tau, -\tau$ ($\tau \in \{+1, -1\}$).
3. By contrast, for every $m \ge 4$ (even or odd) and any closed arc $I \subset S^1$ of positive angular length $< \pi$, there exist linear forms $\ell_1, \dots, \ell_m$ with $m$ distinct interior zeros in $I$ and $w \in \mathbb{R}^m$ such that $f$ has strictly opposite signs at the endpoints of all $m + 1$ sub-arcs.

**(II) Exact Sharp Narrow-Width Bounds and Robust Attainment.** For every choice of unconstrained real weights $W_2, \dots, W_L$ and readout $c$:

1. **Final-layer width $n_L = 1$ ($L \ge 2$):**
   $$N(c^T h_L) \le 3 n_1 \prod_{j=2}^{L-1} (n_j + 1) = \frac{3}{4} \cdot 2 n_1 \prod_{j=2}^L (n_j + 1).$$
   Whenever $n_1$ is even with $E(s) \ge 3$ and $n_j \ge 4$ for all $2 \le j \le L - 1$ (empty when $L = 2$), this bound is **exact** and **robustly attained** on a nonempty ambient open neighborhood (in max-entry / $\infty$-norm, unconstrained in rank) of centers $(W_2^*, \dots, W_L^*, c^*)$ with $\operatorname{rank}(W_j^*) = 2$ for $2 \le j \le L - 1$ and $\operatorname{rank}(W_L^*) = 1$.

2. **Intermediate width $n_j = 1$ ($2 \le j \le L - 1$, $L \ge 3$):**
   $$N(c^T h_L) \le 3 n_1 \prod_{r=2}^{j-1} (n_r + 1),$$
   independent of $n_{j+1}, \dots, n_L$ (complete collapse of deeper branching). Whenever $n_1$ is even with $E(s) \ge 3$ and $n_r \ge 4$ for all $2 \le r \le j - 1$, this bound is **exact** and **robustly attained** on a nonempty ambient open neighborhood of centers $(W_2^*, \dots, W_L^*, c^*)$.

3. **Intermediate width $n_j = 2$ ($2 \le j \le L - 1$, $L \ge 3$):**
   $$N(c^T h_L) \le 2 n_1 \left(\prod_{r=2}^{j-1} (n_r + 1)\right) \left(2 + \prod_{r=j+1}^L (n_r + 1)\right).$$
   Whenever $n_1$ is even with $E(s) \ge 3$, $n_r \ge 4$ for all $r \in \{2, \dots, L - 1\} \setminus \{j\}$, and $n_L \ge 2$, this bound is **exact** and **robustly attained** on a nonempty ambient open neighborhood of rank-two centers $(W_2^*, \dots, W_L^*, c^*)$ at every position $2 \le j \le L - 1$ and every depth $L \ge 3$.

4. **Intermediate width $n_j = 3$ ($2 \le j \le L - 1$, $L \ge 3$):**
   $$N(c^T h_L) \le 4 n_1 \left(\prod_{r=2}^{j-1} (n_r + 1)\right) \left(1 + \prod_{r=j+1}^L (n_r + 1)\right).$$
   Whenever $n_1$ is even with $E(s) \ge 3$, $n_r \ge 4$ for all $r \in \{2, \dots, L - 1\} \setminus \{j\}$, and $n_L \ge 2$, this bound is **exact** and **robustly attained** on a nonempty ambient open neighborhood of rank-two centers $(W_2^*, \dots, W_L^*, c^*)$ at **every** position $2 \le j \le L - 1$ and **every** depth $L \ge 3$.
