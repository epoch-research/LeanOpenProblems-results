import Submission.Core

/-! A polylogarithmic-to-power interval contains a pair of comparable cores. -/

open SimpleGraph Finset
open scoped Classical
namespace EGCore
variable {V : Type*}

def startDiv (b n : ℕ) := (n.log2+1)^b

/-- Discrete form of the fact that exponentials eventually dominate quadratics. -/
private theorem sq_succ_le_two_pow {m : ℕ} (hm : 6 ≤ m) : (m+1)^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [Nat.pow_succ (n := 2) (m := m)]; nlinarith

private theorem exp_beats_line (C m : ℕ) (hm : C*4+8 ≤ m) : C*(2*m+2)+1 ≤ 2^m := by
  have hs := sq_succ_le_two_pow (m := m) (by omega)
  nlinarith

/-- `S₀` and `A` depend on the desired capacity parameters, not on node size `n`.
For `n≥S₀`, there are `J` potential stages and `A^J` is big enough to
force an adjacent pair of comparable core sizes. Even after `J` power steps
the divisor is smaller than the specified small power of `n`. -/
theorem divisor_schedule (q b P : ℕ) (hq : 0 < q) :
    ∃ S₀ A : ℕ, 1 ≤ A ∧ ∀ n ≥ S₀,
      ∃ J : ℕ, 2 * startDiv b n < A^J ∧ (startDiv b n ^ ((2^q)^J))^P ≤ n := by
  let F := 2^q
  let a := 4*q*(b+2)
  let A := 2^a
  let M := 4*(b*P+q+1)+8
  refine ⟨2^(2^(2*M+2)), A, by exact Nat.one_le_two_pow, ?_⟩
  intro n hn
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  let u := n.log2+1
  let d := u.log2
  let m := d/2
  have hu : 2^(2*M+2) ≤ n.log2 := (Nat.le_log2 (by omega)).mpr hn
  have hd : 2*M+2 ≤ d := (Nat.le_log2 (n := u) (by dsimp [u]; omega)).mpr (by dsimp [u]; omega)
  have hm : M ≤ m := by dsimp [m]; omega
  have h2mq : 2*q ≤ d := by dsimp [M] at hd; omega
  let J := d/(2*q)
  have hJpos : 1 ≤ J := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using h2mq)
  have hJle : q*J ≤ m := by
    have hJJ := Nat.mul_div_le d (2*q)
    change 2*q*J ≤ d at hJJ
    dsimp [m]; rw [mul_assoc] at hJJ; omega
  have hJhi : d + 1 ≤ 4*q*J := by
    have hJJ := Nat.lt_mul_div_succ d (b := 2*q) (by positivity)
    change d < 2*q*(J+1) at hJJ
    nlinarith [Nat.mul_le_mul_left q hJpos]
  have hulo : 2^d ≤ u := Nat.log2_self_le (by dsimp [u]; omega)
  have huhi : u < 2^(d+1) := Nat.lt_log2_self
  refine ⟨J, ?_, ?_⟩
  · have hp : u^b ≤ 2^((d+1)*b) := by simpa [pow_mul] using Nat.pow_le_pow_left huhi.le b
    have he : (d+1)*b + 1 < a*J := by dsimp [a]; nlinarith [Nat.mul_le_mul_right b hJhi]
    dsimp [A, startDiv]; change 2*u^b < (2^a)^J
    rw [← pow_mul]
    calc
      2*u^b ≤ 2^((d+1)*b+1) := by rw [pow_succ]; omega
      _ < 2^(a*J) := Nat.pow_lt_pow_right (by decide) he
  · have hem : (2^q)^J ≤ 2^m := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hJle
    have hbnd : (d+1)*(b*P) + 1 ≤ 2^m := by
      have hdm : d+1 ≤ 2*m+2 := by dsimp [m]; omega
      have hen := exp_beats_line (b*P) m (by dsimp [M] at hm; omega)
      nlinarith [Nat.mul_le_mul_right (b*P) hdm]
    have hd2 : 2^(m+m) ≤ 2^d := Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega)
    have hs : (d+1) * b * ((2^q)^J) * P < 2^d := by
      rw [pow_add] at hd2
      have hlt : ((d+1)*(b*P))*((2^q)^J) < (2^m)*(2^m) :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hem)
          (Nat.mul_lt_mul_of_pos_right (by omega : (d+1)*(b*P)<2^m) (by positivity))
      nlinarith
    have hexp : (d+1) * (b * ((2^q)^J) * P) ≤ n.log2 := by dsimp [u] at hulo; nlinarith
    change ((u^b)^((2^q)^J))^P ≤ n
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    calc
      u ^ (b * ((2^q)^J) * P) ≤ (2^(d+1)) ^ (b * ((2^q)^J) * P) :=
        Nat.pow_le_pow_left huhi.le _
      _ ≤ 2^n.log2 := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hexp
      _ ≤ n := Nat.log2_self_le hnpos.ne'


/-- Growth at every step would exceed the ambient vertex count. -/
theorem find_small_jump (g : ℕ → ℕ) {A L n J : ℕ}
    (gJ : g J ≤ n) (g0 : n ≤ 2*L*g 0) (hn : n ≠ 0) (hJ : 2*L < A^J) :
    ∃ i < J, g (i+1) ≤ A*g i := by
  by_contra! h
  have hg : ∀ i ≤ J, A^i * g 0 ≤ g i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      grw [pow_succ, mul_comm (A^i) A, mul_assoc, ih (by omega)]
      exact (h i (by omega)).le
  have hg0 : 0 < g 0 := by by_contra! hh; simp [Nat.le_zero.mp hh] at g0; omega
  have hl := Nat.mul_lt_mul_of_pos_right hJ hg0
  have := hg J le_rfl
  omega

/-- A gap between the strong core and a moderately larger weak core. The powers
`F` and `P` can be chosen freely by the user. -/
theorem exists_core_jump (q b P : ℕ) (hq : 0 < q) (hb : 0 < b) (hP : 0 < P) :
    ∃ S₀ A : ℕ, ∀ (G : SimpleGraph V) (s : Finset V), S₀ ≤ s.card →
      let n := s.card
      let initial := startDiv b n
      (core G s (n/initial) = ∅) ∨
      ∃ L : ℕ, initial ≤ L ∧ 2 ≤ L ∧ L^P ≤ n ∧
        (core G s (n/L)).Nonempty ∧
        (core G s (n/L^((2:ℕ)^q))).card ≤ A*(core G s (n/L)).card := by
  classical
  obtain ⟨S₀, A, hA, hsch⟩ := divisor_schedule q b P hq
  refine ⟨max S₀ 2, A, ?_⟩
  intro G s hs n B
  have hn : 2 ≤ n := le_trans (le_max_right ..) hs
  have hB : 2 ≤ B := by
    dsimp [B, startDiv]
    have hd : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by simpa using hn)
    exact le_trans (by omega : 2 ≤ n.log2+1) (Nat.le_self_pow hb.ne' _)
  rcases (core G s (n/B)).eq_empty_or_nonempty with h | hne
  · left; exact h
  right
  obtain ⟨J, hj, hp⟩ := hsch n (le_trans (le_max_left ..) hs)
  let L (i : ℕ) := B ^ ((2^q)^i)
  let g (i : ℕ) := (core G s (n/L i)).card
  have h0 : L 0 = B := by simp [L]
  have hLB i : B ≤ L i := by apply Nat.le_self_pow; positivity
  have hmono i : n / L i ≤ n / B := Nat.div_le_div_left (hLB i) (by omega)
  have hsuc i : L (i+1) = (L i)^((2:ℕ)^q) := by dsimp [L]; rw [pow_succ (2^q), pow_mul]
  have hpos : 0 < n/B := by
    apply Nat.div_pos _ (by omega)
    exact (hLB J).trans <| (Nat.le_self_pow hP.ne' (L J)).trans hp
  have hg0 : n ≤ 2*B*g 0 := by
    have h := le_card_core hne
    change n / B ≤ (core G s (n/B)).card at h
    have ht := Nat.lt_mul_div_succ n (show 0 < B by omega)
    dsimp [g]; rw [h0]
    nlinarith [Nat.mul_le_mul_left B h, Nat.mul_le_mul_left B (show 1 ≤ n/B by omega)]
  obtain ⟨i, hi, hgi⟩ := find_small_jump g (n := n) (Finset.card_le_card (core_subset ..)) hg0 (by omega) hj
  refine ⟨L i, hLB i, hB.trans (hLB i), ?_, hne.mono (core_antitone G s (hmono i)), ?_⟩
  · exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega : B > 0)
      (Nat.pow_le_pow_right (by positivity : (2:ℕ)^q > 0) hi.le)) _).trans hp
  · simpa [g, hsuc] using hgi

/-- On deleting vertices with excessively large forward load, only a small
fraction of the high core is lost. Explicit factorial-free, integer estimates. -/
theorem core_hub_bound (G : SimpleGraph V) (s : Finset V) (L F c r : ℕ)
    (hL : 1 ≤ L) (hF : 1 ≤ F) (hexp : c+r ≤ F) :
    let n := s.card
    let H := core G s (n/L)
    let W := core G s (n/L^F)
    let Z := hubs G H (s \ W) (n/L^c)
    Z.card ≤ n / L^r := by
  classical
  intro n H W Z
  have hLF : L ≤ L^F := Nat.le_self_pow (by omega) L
  have hHW : H ⊆ W := core_antitone G s (Nat.div_le_div_left hLF (by omega))
  have z0 := hubs_pressure G H (s \ W) (n/L^c)
  change Z.card * (n/L^c+1) ≤ _ at z0
  have z1 := degree_to_exterior_sum hHW
  change ∑ v ∈ H, degreeOn G (s \ W) v ≤ (s \ W).card*(n/L^F) at z1
  have z2 : Z.card * (n/L^c+1) ≤ n*(n/L^F) :=
    z0.trans (z1.trans (Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)))
  have hp : ∀ d : ℕ, 0 < L^d := fun _ ↦ pow_pos (by omega) _
  apply (Nat.le_div_iff_mul_le (hp r)).mpr
  by_cases hn : n = 0
  · have z3 : Z ⊆ s := (hubs_subset ..).trans (core_subset ..)
    have hh : Z.card ≤ n := Finset.card_le_card z3
    simp_all
  have hpow : L^c * L^r ≤ L^F := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) hexp
  have hl : (n/L^F)*(L^c * L^r) ≤ n :=
    (Nat.mul_le_mul_left _ hpow).trans (Nat.div_mul_le_self ..)
  have hf : n ≤ L^c*(n/L^c+1) := (Nat.lt_mul_div_succ _ (hp c)).le
  have hh : n*(Z.card * L^r) ≤ n*n := calc
    _ ≤ (L^c*(n/L^c+1))*(Z.card * L^r) := Nat.mul_le_mul_right _ hf
    _ = (Z.card * (n/L^c+1))*(L^c * L^r) := by ring
    _ ≤ (n*(n/L^F))*(L^c * L^r) := Nat.mul_le_mul_right _ z2
    _ = n*((n/L^F)*(L^c*L^r)) := by ring
    _ ≤ n*n := Nat.mul_le_mul_left _ hl
  exact Nat.le_of_mul_le_mul_left hh (by omega)

end EGCore
