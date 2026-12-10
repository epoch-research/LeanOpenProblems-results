import FormalConjecturesUtil

/-! # Discrete capacity accounting for a routed block

With ambient order `s` and denominator `L`, `tier e = floor(s/L^e)`.
The room hypotheses below are deliberately much stronger than the amount needed by
one inequality: they permit simultaneous scheduling and bounded exceptional sets. -/
namespace EGScale

/-- The output scale provided by the degree-deficiency gap argument. -/
structure Scale (s L : ℕ) : Prop where
  large : 1024 ≤ L
  room : L^256 ≤ s

variable {s L : ℕ}

def tier (s L e : ℕ) : ℕ := s / L^e

namespace Scale

theorem pos (h : Scale s L) : 0<L := by have := h.large; omega

theorem lpowsucc (h : Scale s L) (a b : ℕ) (hab : a≤b) : L^a ≤ L^b :=
  Nat.pow_le_pow_right h.pos hab

theorem big (h : Scale s L) (e : ℕ) (he : e≤256) : L^e ≤ s := (h.lpowsucc _ _ he).trans h.room

theorem posTier (h : Scale s L) {e} (he : e≤256) : 0<tier s L e :=
  Nat.div_pos (h.big _ he) (Nat.pow_pos h.pos)

theorem low (h : Scale s L) {e} (he : e≤256) : s ≤ 2*L^e*tier s L e := by
  have hp := h.posTier he
  have hle : 1 + tier s L e ≤ 2*tier s L e := by omega
  have hlt := Nat.lt_mul_div_succ s (Nat.pow_pos h.pos (n:=e))
  have hm := Nat.mul_le_mul_left (L^e) hle
  simp only [tier] at *
  nlinarith only [hlt,hm]

theorem up (s L e : ℕ) : tier s L e * L^e ≤ s := Nat.div_mul_le_self ..

theorem mulTier (h : Scale s L) {i e u : ℕ} (hi : u+i ≤ e) :
    L^i * tier s L e ≤ tier s L u := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos h.pos)).mpr
  calc
    _ = tier s L e * L^(u+i) := by rw [pow_add]; ring
    _ ≤ tier s L e * L^e := Nat.mul_le_mul_left _ (h.lpowsucc _ _ hi)
    _ ≤ s := up ..

theorem const_mulTier (h : Scale s L) {i e u : ℕ} {C} (hC : C≤L) (hi : u+i+1 ≤ e) :
    C*L^i*tier s L e ≤ tier s L u := by
  calc
    C*L^i*tier s L e ≤ L*L^i*tier s L e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC)
    _ = L^(i+1)*tier s L e := by rw [pow_succ]; ring
    _ ≤ tier s L u := h.mulTier (by omega)

theorem pow_le_tier (h : Scale s L) {i e : ℕ} (hi : i+e≤256) : L^i ≤ tier s L e := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos h.pos)).mpr
  rw [← pow_add]; exact h.big _ hi

/-- Outbound maximum degree after discarding the busy hubs. -/
abbrev D (s L : ℕ) := tier s L 32

/-- Number of hits requested in each of the BFS/shell predecessor sets. -/
abbrev hits (s L : ℕ) := tier s L 8

/-- Simultaneous bounds on within-block and outbound jobs; `m` counts remaining
outbound edges before the discard of the busiest hubs. -/
theorem jobs (h : Scale s L) {m : ℕ} (hm : m ≤ s*tier s L 256) :
    64*(s+m) ≤ (D s L)^2 := by
  have hsd : s ≤ 2*L^32*D s L := h.low (by decide)
  have hld : L^33 ≤ D s L := h.pow_le_tier (by decide)
  have hlarge := h.large
  have h128 : 256 ≤ L := by omega
  have h128s : 128*s ≤ (D s L)^2 := calc
    128*s ≤ 128*(2*L^32*D s L) := Nat.mul_le_mul_left _ hsd
    _ = 256 * L^32 * D s L := by ring
    _ ≤ L * L^32 * D s L := by gcongr
    _ = L^33 * D s L := by ring
    _ ≤ (D s L)^2 := by rw [pow_two]; gcongr
  have h128m : 128*m ≤ (D s L)^2 := calc
    128*m ≤ 128*(s*tier s L 256) := Nat.mul_le_mul_left _ hm
    _ ≤ 128*((2*L^32*D s L)*tier s L 256) := by gcongr
    _ = 256*L^32*tier s L 256*D s L := by ring
    _ ≤ (D s L)^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (h.const_mulTier h128 (by decide))
  omega

theorem hubs (h : Scale s L) {m z : ℕ} (hm : m ≤ s*tier s L 256) (hz : z*D s L ≤ m) :
    z ≤ D s L := by
  have h1 := h.jobs hm
  have h2 := h.posTier (show 32≤256 by decide)
  exact (Nat.mul_le_mul_right_iff h2).mp (by nlinarith only [hz,h1])

/-- A block of size at least `s/(2L)` strictly exceeds the exceptional hub budget. -/
theorem smallD (h : Scale s L) {b : ℕ} (hb : s ≤ 2*L*b) : 128*D s L ≤ b := by
  have hnum : 256*L ≤ L^32 := (Nat.mul_le_mul_right _ (show 256≤L by have := h.large;omega)).trans
    (by rw [← pow_two]; exact h.lpowsucc _ _ (by decide))
  apply (Nat.mul_le_mul_right_iff (h.pos : 0<L)).mp
  have hm := Nat.mul_le_mul_left (D s L) hnum
  have := up s L 32
  nlinarith only [hm,this,hb]

/-- Core BFS predecessor sets: floor(`b/(16(k+1)^2)`) is large compared to the
sparsity threshold when `s ≤ 2L·b` and `k ≤ 2L`. -/
theorem pred_size (h : Scale s L) {k b : ℕ} (hb : s ≤ 2*L*b) (hk : k ≤ 2*L) :
    tier s L 4 ≤ b/(16*(k+1)^2) := by
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  have hh := h.large
  have hs : k+1 ≤ 3*L := by omega
  have h3 := Nat.pow_le_pow_left hs 2
  have hg : 288 ≤ L := by omega
  apply (Nat.mul_le_mul_right_iff (show 0<2*L by positivity)).mp
  calc
    tier s L 4 * (16*(k+1)^2) * (2*L) ≤ tier s L 4 * (16*(3*L)^2)*(2*L) := by gcongr
    _ = (288*L^3)*(tier s L 4) := by ring
    _ ≤ s := by simpa [tier] using (h.const_mulTier (u:=0) hg (show 0+3+1≤4 by decide))
    _ ≤ b*(2*L) := by simpa [Nat.mul_comm] using hb

/-- Combined core plus shell predecessor families are polynomially bounded. -/
theorem family_card (h : Scale s L) {k b : ℕ} (hb : b ≤ s) (hk : k ≤ 2*L) :
    (16*k+4)*(b+1)^2+s ≤ s^4 := by
  have hh := h.large
  have hL2 := h.big 2 (by decide)
  have hLs : 0<s := by nlinarith
  have h1 : 16*k+4 ≤ 33*L := by omega
  have h2 : b+1 ≤ 2*s := by omega
  calc
    _ ≤ (33*L)*(2*s)^2+s := by gcongr
    _ = 132*L*s^2+s := by ring
    _ ≤ s*s^2+s := by
      have h132 : 132*L ≤ s := by nlinarith [Nat.mul_le_mul (show 132≤L by omega) (le_refl L)]
      gcongr
    _ ≤ 2*s^3 := by nlinarith [Nat.pow_le_pow_right hLs (show 1≤3 by decide)]
    _ ≤ s^4 := by
      rw [show s^4=s*s^3 by ring]
      gcongr
      nlinarith

/-- Deterministic repeated-hitting cost. The greedy half-cover logarithm can be
bounded here by `g`, a multiple of the logarithm of the ambient order. -/
theorem sample (h : Scale s L) {g b f : ℕ} (hb : s ≤ 2*L*b)
    (hf : tier s L 4 ≤ f) (hg : g^2 ≤ L) :
    2*(hits s L * (4*s / (f - hits s L) + 4)* g)*g ≤ b := by
  let H := hits s L
  let f0 := tier s L 4
  have hlarge := h.large
  have hHf : 2*H ≤ f0 := by
    simpa [H,f0] using h.const_mulTier (L:=L) (i:=0) (u:=4) (e:=8) (C:=2) (by omega) (by decide)
  have hpos : 0<f0 := h.posTier (by decide)
  have hsf := h.low (show 4≤256 by decide)
  have hsf' : s ≤ 4 * L^4 * (f-H) := by
    dsimp only [f0] at *
    have hh : f0 ≤ 2*(f-H) := by omega
    have := Nat.mul_le_mul_left (2*L^4) hh
    nlinarith only [hsf,this]
  have hden : 0 < f-H := by omega
  have hratio : 4*s/(f-H) ≤ 16*L^4 := by
    apply Nat.div_le_of_le_mul
    nlinarith only [hsf']
  have hbig := h.lpowsucc 1 4 (by decide)
  have hratio' : 4*s/(f-H) + 4 ≤ 20*L^4 := by simp only [pow_one] at hbig; omega
  have hcomp := h.const_mulTier (i:=6) (u:=0) (e:=8) (C:=80) (by omega) (by decide)
  apply (Nat.mul_le_mul_right_iff (show 0<2*L by positivity)).mp
  calc
    _ = H*g^2*((4*s/(f-H)+4)*(4*L)) := by ring
    _ ≤ H*L*((20*L^4)*(4*L)) := by gcongr
    _ = 80*L^6*tier s L 8 := by dsimp [H]; ring
    _ ≤ s := by simpa [tier] using hcomp
    _ ≤ _ := by simpa [Nat.mul_comm] using hb

/-- Conservative pointwise degree and forbidden-vertex budgets all stay below the
number of hits in the layer/cut sets. -/
theorem hit_room (h : Scale s L) : 1024*L^2*D s L ≤ hits s L :=
  h.const_mulTier h.large (by decide)

/-- Explicit sampling parameters for `EGNets.multiHit`: f = tier 5, C = 2L⁵,
 K = tier 8, J ≤ s⁴, selection logarithm g=4(log₂s+1). -/
theorem select (h : Scale s L) {b : ℕ} (hb : s ≤ 2*L*b)
    (hlog : (s.log2+1)^8 ≤ L) :
    b ≤ s →
    0 < tier s L 5 ∧ 0 < 2*L^5 ∧ b ≤ 2*L^5*tier s L 5 ∧
    s^4 < 2^(4*(s.log2+1)) ∧ hits s L + tier s L 5 ≤ tier s L 4 ∧
    2*(hits s L * ((2*L^5)*(4*(s.log2+1))))*(s.log2+1) ≤ b := by
  intro hbs
  have hh := h.large
  have he : 1 ≤ s.log2+1 := by omega
  have hl : (s.log2+1)^2 ≤ L := (Nat.pow_le_pow_right he (by decide : 2≤8)).trans hlog
  refine ⟨h.posTier (by decide), by positivity, hbs.trans (h.low (by decide)), ?_, ?_, ?_⟩
  · rw [Nat.mul_comm 4, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_log2_self (by decide)
  · have hw : hits s L ≤ tier s L 5 := by simpa using h.mulTier (i:=0) (e:=8) (u:=5) (by decide)
    have hw' : 2*tier s L 5 ≤ tier s L 4 := by
      have := h.mulTier (i:=1) (e:=5) (u:=4) (by decide)
      rw [pow_one] at this; exact (Nat.mul_le_mul_right _ (show 2≤L by omega)).trans this
    omega
  · apply (Nat.mul_le_mul_right_iff (show 0 < 2*L by positivity)).mp
    calc
      _ = 32*(s.log2+1)^2*L^6*hits s L := by ring
      _ ≤ 32*L^7*hits s L := by rw [pow_succ (n:=6)]; nlinarith only [Nat.mul_le_mul_right (32*L^6*hits s L) hl]
      _ ≤ s := by simpa [tier] using (h.const_mulTier (u:=0) (e:=8) (i:=7)
        (show 32≤L by omega) (by decide))
      _ ≤ _ := by simpa [Nat.mul_comm] using hb

/-- Bounds for the path scheduler using `R=2·L²·D`, `N=D`. The last
inequality leaves room to ban *all* discarded hubs as well as forbidden vertices
and spent edges: the cut-layer oracle asks for `|F|+3r < hits`. -/
theorem sched (h : Scale s L) {m z jobs len ep batch : ℕ}
    (hm : m ≤ s*tier s L 256) (hz : z ≤ D s L)
    (hj : jobs ≤ 32*(s+m)) (hlen : len ≤ L^2)
    (hep : ep ≤ 32*(D s L + 1)) (hb : batch ≤ 32*(D s L + 1)) :
    0 < 2*L^2*D s L ∧ jobs*(len+1) ≤ (2*L^2*D s L)*D s L ∧
    (D s L + batch*(len+3) + z) + 3*(2*(2*L^2*D s L + ep)) < hits s L := by
  let d := D s L
  have hd : 0 < d := h.posTier (by decide)
  have hh := h.large
  have hL : 1 ≤ L^2 := Nat.pow_pos h.pos
  have hj₂ : jobs ≤ d*d := by have := h.jobs hm; dsimp only [d]; rw [←pow_two]; omega
  have hep' : ep ≤ 64*d := by change ep ≤ 32*(d+1) at hep; omega
  have hb' : batch ≤ 64*d := by change batch ≤ 32*(d+1) at hb; omega
  have hz' : z ≤ d := hz
  have hlen' : len+3 ≤ 4*L^2 := by omega
  refine ⟨by change 0 < 2*L^2*d; positivity, ?_, ?_⟩
  · change _ ≤ 2*L^2*d*d
    calc
      _ ≤ (d*d)*(2*L^2) := by gcongr; omega
      _ = _ := by ring
  · change d + batch*(len+3) + z + 3*(2*(2*L^2*d + ep)) < _
    apply lt_of_lt_of_le _ h.hit_room
    have hba := Nat.mul_le_mul hb' hlen'
    have hh' := Nat.mul_le_mul_left d hL
    change _ < 1024*L^2*d
    nlinarith only [hba,hh',hz',hep',hd]

/-- A coarse length bound for fan and core concatenation. -/
theorem route_len (h : Scale s L) {j k : ℕ} (hj : j ≤ L) (hk : k ≤ 2*L) :
    2*j + (16*k + 2) ≤ L^2 := by
  have hh := h.large
  nlinarith [Nat.mul_le_mul (show 36≤L by omega) (le_refl L)]

end Scale
end EGScale
