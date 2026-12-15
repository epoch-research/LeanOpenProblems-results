import FormalConjecturesUtil

/-!
# Smooth parts and local Sidon bounds

`best X` is the largest number of elements of `X` whose cubes are Sidon.
`relax k N` imposes the Sidon condition separately within each class of
integers whose prime factors above `k` are the same (with multiplicity).
-/

namespace CubeTransfer
open Finset
noncomputable section

/-- Sidon condition on the *roots*. -/
def Safe (X : Finset ℕ) : Prop :=
  ∀ ⦃a⦄, a ∈ X → ∀ ⦃b⦄, b ∈ X → ∀ ⦃c⦄, c ∈ X → ∀ ⦃d⦄, d ∈ X →
    a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

lemma safe_iff (X : Finset ℕ) :
    Safe X ↔ IsSidon (↑(X.image (fun a ↦ a ^ 3)) : Set ℕ) := by
  constructor
  · intro h a ha c hc b hb d hd e
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hc
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hd
    simpa only [Nat.pow_left_inj (by decide : 3 ≠ 0)] using h hu hv hw hz e
  · intro h a ha b hb c hc d hd e
    simpa only [Nat.pow_left_inj (by decide : 3 ≠ 0)] using
      h _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hc)
        _ (mem_image_of_mem _ hb) _ (mem_image_of_mem _ hd) e

lemma Safe.mono {X Y : Finset ℕ} (h : Safe Y) (sub : X ⊆ Y) : Safe X :=
  fun _ ha _ hb _ hc _ hd ↦ h (sub ha) (sub hb) (sub hc) (sub hd)

lemma Safe.div_image {X Y : Finset ℕ} {b : ℕ} (hb : 0 < b) (h : Safe Y)
    (hXY : ∀ i ∈ X, b * i ∈ Y) : Safe X := by
  intro i hi j hj u hu v hv e
  have eq : (b * i) ^ 3 + (b * j) ^ 3 = (b * u) ^ 3 + (b * v) ^ 3 := by
    simp only [mul_pow, ← mul_add, e]
  simpa only [Nat.mul_right_inj hb.ne'] using h (hXY i hi) (hXY j hj) (hXY u hu) (hXY v hv) eq

private lemma exists_best (X : Finset ℕ) :
    ∃ Y : Finset ℕ, Y ⊆ X ∧ Safe Y ∧ ∀ Z ⊆ X, Safe Z → Z.card ≤ Y.card := by
  classical
  let s := X.powerset.filter Safe
  have h : ∅ ∈ s := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Safe]⟩
  obtain ⟨Y, hY, hmax⟩ := exists_max_image s card ⟨_, h⟩
  obtain ⟨hYX, hSafe⟩ := mem_filter.mp hY
  exact ⟨Y, mem_powerset.mp hYX, hSafe,
    fun Z sub hZ ↦ hmax Z (mem_filter.mpr ⟨mem_powerset.mpr sub, hZ⟩)⟩

/-- Maximum cardinality in `X` (in the real numbers, for normalization). -/
def best (X : Finset ℕ) : ℝ := ((exists_best X).choose.card : ℝ)

lemma best_attained (X : Finset ℕ) : ∃ Y ⊆ X, Safe Y ∧ (Y.card : ℝ) = best X :=
  ⟨_, (exists_best X).choose_spec.1, (exists_best X).choose_spec.2.1, rfl⟩

lemma card_le_best {X Y : Finset ℕ} (h : Y ⊆ X) (s : Safe Y) : (Y.card : ℝ) ≤ best X :=
  Nat.cast_le.mpr ((exists_best X).choose_spec.2.2 Y h s)

lemma best_nonneg (X : Finset ℕ) : 0 ≤ best X := Nat.cast_nonneg _

lemma best_le_card (X : Finset ℕ) : best X ≤ X.card :=
  Nat.cast_le.mpr (card_le_card (exists_best X).choose_spec.1)

lemma best_mono {X Y : Finset ℕ} (h : X ⊆ Y) : best X ≤ best Y := by
  obtain ⟨Z, hZ, hS, e⟩ := best_attained X
  exact e ▸ card_le_best (hZ.trans h) hS

@[simp] lemma best_empty : best ∅ = 0 := le_antisymm (by simpa using best_le_card ∅) (best_nonneg _)

lemma best_le_add_one {X Y : Finset ℕ} {k : ℕ} (h : X ⊆ insert k Y) : best X ≤ best Y + 1 := by
  obtain ⟨Z, hZ, hS, e⟩ := best_attained X
  have sub : Z.erase k ⊆ Y := by
    intro n hn
    obtain ⟨hne, hn⟩ := mem_erase.mp hn
    exact (mem_insert.mp (h (hZ hn))).resolve_left hne
  have h1 := card_le_best sub (hS.mono (erase_subset k Z))
  have h2 : Z.card ≤ (Z.erase k).card + 1 := by
    by_cases h : k ∈ Z
    · rw [card_erase_of_mem h]; omega
    · simp [erase_eq_of_notMem h]
  rw [← e]
  exact (by exact_mod_cast h2 : (Z.card : ℝ) ≤ (Z.erase k).card + (1 : ℝ)).trans
    (by gcongr)

/-- Optimum size in the question. -/
def opt (n : ℕ) := best (Icc 1 n)

lemma opt_le (n : ℕ) : opt n ≤ n := by simpa [opt] using best_le_card (Icc 1 n)

lemma opt_iff (c : ℝ) (N : ℕ) :
    c * (N : ℝ) ≤ opt N ↔ ∃ S : Finset ℕ,
      S ⊆ (Icc 1 N).image (fun n => n ^ 3) ∧
      IsSidon (S : Set ℕ) ∧ c * (N : ℝ) ≤ (S.card : ℝ) := by
  constructor
  · intro h
    obtain ⟨Y, hY, hS, e⟩ := best_attained (Icc 1 N)
    refine ⟨_, image_mono _ hY, (safe_iff Y).mp hS, ?_⟩
    rw [card_image_of_injective _ (Nat.pow_left_injective (by decide : 3 ≠ 0)), e]
    exact h
  · rintro ⟨S, hs, hS, hc⟩
    let Y := (Icc 1 N).filter (fun n ↦ n ^ 3 ∈ S)
    have eq : Y.image (fun n ↦ n ^ 3) = S := by
      apply Subset.antisymm
      · intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
        exact (mem_filter.mp hi).2
      · intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_image.mp (hs ha)
        exact mem_image_of_mem _ (mem_filter.mpr ⟨hi, ha⟩)
    rw [← eq] at hS hc
    rw [card_image_of_injective _ (Nat.pow_left_injective (by decide : 3 ≠ 0))] at hc
    exact hc.trans (card_le_best (filter_subset _ _) ((safe_iff Y).mpr hS))

/-- All factors of a member of `box k n` are at most `k`. -/
def box (k n : ℕ) := n.smoothNumbersUpTo (k + 1)

def rough (k n : ℕ) := (Icc 1 n).filter (Nat.Coprime k.factorial)

def mid (s t n : ℕ) := (box t n).filter (Nat.Coprime s.factorial)

lemma mem_box {k n a : ℕ} : a ∈ box k n ↔ a ≤ n ∧ a ∈ (k+1).smoothNumbers :=
  Nat.mem_smoothNumbersUpTo

lemma mem_rough {k n a : ℕ} :
    a ∈ rough k n ↔ 0 < a ∧ a ≤ n ∧ k.factorial.Coprime a := by
  simp only [rough, mem_filter, mem_Icc, and_assoc]; rfl

lemma mem_mid {s t n a : ℕ} :
    a ∈ mid s t n ↔ (a ≤ n ∧ a ∈ (t+1).smoothNumbers) ∧ s.factorial.Coprime a := by
  rw [mid, mem_filter, mem_box]

lemma box_eq {t n : ℕ} (hn : n ≤ t) : box t n = Icc 1 n := by
  ext a
  rw [mem_box, mem_Icc]
  exact ⟨fun h ↦ ⟨Nat.pos_of_ne_zero h.2.1, h.1⟩,
    fun h ↦ ⟨h.2, Nat.mem_smoothNumbers_of_lt h.1 (Nat.lt_succ_of_le (h.2.trans hn))⟩⟩

lemma smooth_split {n : ℕ} (h : 0 < n) (k : ℕ) :
    ∃ a b : ℕ, a ∈ (k+1).smoothNumbers ∧ k.factorial.Coprime b ∧ n = b * a := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hc : k.factorial.Coprime n
    · exact ⟨1, n, Nat.mem_smoothNumbers'.mpr (fun p hp d ↦ (hp.not_dvd_one d).elim), hc, (mul_one _).symm⟩
    contrapose! hc
    refine Nat.coprime_of_dvd fun p hp hpk hpn ↦ ?_
    obtain ⟨m, hm⟩ := hpn
    have h1 : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ h : 0 < p * m)
    have h2 : m < n := by rw [hm]; simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt h1
    obtain ⟨a,b,ha,hb,eq⟩ := ih m h2 h1
    have h3 : p ∈ (k+1).smoothNumbers :=
      Nat.mem_smoothNumbers_of_lt hp.pos (Nat.lt_succ_of_le (hp.dvd_factorial.mp hpk))
    exact hc _ _ (Nat.mul_mem_smoothNumbers h3 ha) hb (by rw [hm, eq]; ring)

lemma coprime_smooth {k a b : ℕ} (ha : a ∈ (k+1).smoothNumbers) (hb : k.factorial.Coprime b) :
    b.Coprime a := by
  refine Nat.coprime_of_dvd fun p hp hpb hpa ↦ ?_
  have hpk : p ∣ k.factorial := hp.dvd_factorial.mpr
    (Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp ha p hp hpa))
  exact hp.ne_one ((Nat.Coprime.of_dvd hpk hpb hb).eq_one_of_dvd dvd_rfl)

/-- Products of a rough and a smooth factor have unique coordinates. -/
lemma split_inj {t a b c d : ℕ} (ha : a ∈ (t+1).smoothNumbers)
    (hc : c ∈ (t+1).smoothNumbers) (hb : t.factorial.Coprime b)
    (hd : t.factorial.Coprime d) (eq : b * a = d * c) : b = d := by
  exact Nat.dvd_antisymm
    ((coprime_smooth hc hb).dvd_of_dvd_mul_right (eq ▸ dvd_mul_right _ _))
    ((coprime_smooth ha hd).dvd_of_dvd_mul_right (eq.symm ▸ dvd_mul_right _ _))

/-- Sum of local optima, relaxing the Sidon constraint across different rough parts. -/
def relax (k n : ℕ) : ℝ := ∑ b ∈ rough k n, best (box k (n / b))

/-- The contribution of a single `t`-rough component to `relax s n`. -/
def localCap (s t n : ℕ) : ℝ := ∑ b ∈ mid s t n, best (box s (n / b))

lemma localCap_eq {s t n : ℕ} (h : n ≤ t) : localCap s t n = relax s n := by
  rw [localCap, mid, box_eq h]; rfl
/-- Split the `t`-smooth numbers according to factors exceeding `s`. -/
lemma best_box_le (s t n : ℕ) : best (box t n) ≤ localCap s t n := by
  obtain ⟨X, hX, hSafe, he⟩ := best_attained (box t n)
  let Y := fun b ↦ (box s (n/b)).filter (fun a ↦ b * a ∈ X)
  have sub : X ⊆ (mid s t n).biUnion (fun b ↦ (Y b).image (b * ·)) := by
    intro x hx
    obtain ⟨hle, hm⟩ := mem_box.mp (hX hx)
    have hp := Nat.pos_of_ne_zero hm.1
    obtain ⟨a, b, ha, hb, eq⟩ := smooth_split hp s
    have hp' : 0 < b := Nat.pos_of_mul_pos_right (eq ▸ hp : 0 < b * a)
    have hd : b ∣ x := ⟨a, eq⟩
    refine mem_biUnion.mpr ⟨b, mem_mid.mpr ⟨⟨(Nat.le_of_dvd hp hd).trans hle,
      Nat.mem_smoothNumbers_of_dvd hm hd⟩, hb⟩, ?_⟩
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_box.mpr ⟨(Nat.le_div_iff_mul_le hp').mpr
      (by rw [mul_comm, ← eq]; exact hle), ha⟩, eq ▸ hx⟩, eq.symm⟩
  calc
    _ = (X.card : ℝ) := he.symm
    _ ≤ ↑(∑ b ∈ mid s t n, #((Y b).image (b * ·))) :=
      Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)
    _ ≤ localCap s t n := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro b hb
      have hp := Nat.pos_of_ne_zero (mem_mid.mp hb).1.2.1
      have hY : Safe (Y b) := hSafe.div_image hp (fun _ h ↦ (mem_filter.mp h).2)
      exact (Nat.cast_le.mpr card_image_le).trans (card_le_best (filter_subset _ _) hY)

lemma opt_le_relax (s n : ℕ) : opt n ≤ relax s n := by
  have h := best_box_le s n n
  rw [box_eq le_rfl, localCap_eq le_rfl] at h
  exact h

lemma relax_le (s n : ℕ) : relax s n ≤ n := by
  let Y := fun b ↦ (box s (n/b)).image (b * ·)
  have hD : (rough s n : Set ℕ).PairwiseDisjoint Y := by
    intro b hb d hd hbd
    apply disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨a, ha, e₁⟩ := mem_image.mp h₁
    obtain ⟨c, hc, e₂⟩ := mem_image.mp h₂
    exact hbd (split_inj (mem_box.mp ha).2 (mem_box.mp hc).2 (mem_rough.mp hb).2.2
      (mem_rough.mp hd).2.2 (e₁.trans e₂.symm))
  have sub : (rough s n).biUnion Y ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have hp := (mem_rough.mp hb).1
    exact mem_Icc.mpr ⟨Nat.mul_pos hp (Nat.pos_of_ne_zero (mem_box.mp ha).2.1),
      (mul_comm _ _).trans_le ((Nat.le_div_iff_mul_le hp).mp (mem_box.mp ha).1)⟩
  calc
    _ ≤ (#((rough s n).biUnion Y) : ℝ) := by
      rw [card_biUnion hD, Nat.cast_sum]
      refine sum_le_sum fun b hb ↦ ?_
      have hi : Function.Injective (b * ·) := fun _ _ ↦
        Nat.eq_of_mul_eq_mul_left (mem_rough.mp hb).1
      rw [show Y b = _ from rfl, card_image_of_injective _ hi]
      exact best_le_card _
    _ ≤ n := by simpa using Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub)

/-- Regrouping the summands, with no inequality. -/
lemma regroup {s t : ℕ} (hst : s ≤ t) (n : ℕ) :
    relax s n = ∑ b ∈ rough t n, localCap s t (n / b) := by
  unfold localCap relax
  rw [sum_sigma' (rough t n) (fun b ↦ mid s t (n / b))
    (fun b a ↦ best (box s (n / b / a)))]
  symm
  refine sum_bij (fun x _ ↦ x.1 * x.2) ?_ ?_ ?_ ?_
  · rintro ⟨b,a⟩ hx
    obtain ⟨hb,ha⟩ := mem_sigma.mp hx
    obtain ⟨hp, _, hc⟩ := mem_rough.mp hb
    obtain ⟨⟨hl, hs⟩, hd⟩ := mem_mid.mp ha
    exact mem_rough.mpr ⟨Nat.mul_pos hp (Nat.pos_of_ne_zero hs.1),
      (mul_comm _ _).trans_le ((Nat.le_div_iff_mul_le hp).mp hl),
      Nat.coprime_mul_iff_right.mpr ⟨hc.of_dvd_left (Nat.factorial_dvd_factorial hst), hd⟩⟩
  · rintro ⟨b,a⟩ hx ⟨d,c⟩ hy (e : b*a = d*c)
    obtain ⟨hb,ha⟩ := mem_sigma.mp hx
    obtain ⟨hd,hc⟩ := mem_sigma.mp hy
    have ebd : b = d := split_inj (mem_mid.mp ha).1.2 (mem_mid.mp hc).1.2
      (mem_rough.mp hb).2.2 (mem_rough.mp hd).2.2 e
    subst d
    have eac : a = c := Nat.eq_of_mul_eq_mul_left (mem_rough.mp hb).1 e
    subst c
    rfl
  · intro x hx
    obtain ⟨hp, hl, hs⟩ := mem_rough.mp hx
    obtain ⟨a,b,ha,hb,e⟩ := smooth_split hp t
    have bp : 0 < b := Nat.pos_of_mul_pos_right (e ▸ hp : 0 < b * a)
    refine ⟨⟨b,a⟩, mem_sigma.mpr ⟨mem_rough.mpr ⟨bp, (Nat.le_of_dvd hp ⟨a,e⟩).trans hl, hb⟩,
      mem_mid.mpr ⟨⟨(Nat.le_div_iff_mul_le bp).mpr (by change a * b ≤ n; rw [mul_comm, ← e]; exact hl), ha⟩, hs.of_dvd_right (by change a ∣ x; rw [e]; exact dvd_mul_left _ _)⟩⟩,
      e.symm⟩
  · intro x _
    rw [Nat.div_div_eq_div_mul]

lemma relax_anti (n : ℕ) : Antitone (fun s ↦ relax s n) := by
  intro s t hst
  change relax t n ≤ relax s n
  rw [regroup hst]
  exact sum_le_sum (fun _ _ ↦ best_box_le ..)

end
end CubeTransfer
