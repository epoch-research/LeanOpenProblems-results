import Submission.WeightedGaugeBridge30

/-! RerootGap30 -/
namespace Erdos101.RerootGap30

open Filter Finset Matrix FrequencyPrime23 LocalGauge26 WeightedGaugeBridge30
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Site := ℤ × ℤ

def rows (r : ℝ) : Finset ℤ := Icc (- (⌈r⌉₊ : ℤ)) (⌈r⌉₊ : ℤ)

theorem card_rows (r : ℝ) : (rows r).card = 2 * ⌈r⌉₊ + 1 := by
  rw [rows, Int.card_Icc]
  omega

private theorem in_rows {r : ℝ} (hr : 0 ≤ r) {a : ℤ} (ha : (a : ℝ)^2 ≤ r^2) : a ∈ rows r := by
  have h : |(a : ℝ)| ≤ (⌈r⌉₊ : ℝ) := (sq_le_sq.mp ha).trans (by simpa only [abs_of_nonneg hr] using Nat.le_ceil r)
  have ⟨hl, hu⟩ := abs_le.mp h
  apply mem_Icc.mpr
  exact_mod_cast And.intro hl hu

open Classical in
def disk (r : ℝ) : Finset Site :=
  ((rows r) ×ˢ (rows r)).filter fun z => 0 ≤ r ∧ (z.1 : ℝ)^2 + (z.2 : ℝ)^2 ≤ r^2

@[simp] theorem mem_disk {r : ℝ} {z : Site} :
    z ∈ disk r ↔ 0 ≤ r ∧ (z.1 : ℝ)^2 + (z.2 : ℝ)^2 ≤ r^2 := by
  classical
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro ⟨hr,hz⟩
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨in_rows hr ?_, in_rows hr ?_⟩, hr, hz⟩ <;>
      linarith only [hz, sq_nonneg (z.1 : ℝ), sq_nonneg (z.2 : ℝ)]

def shift (h : Site) (S : Finset Site) : Finset Site := S.map ⟨(· + h), add_left_injective h⟩

@[simp] theorem mem_shift {h z : Site} {S : Finset Site} : z ∈ shift h S ↔ z - h ∈ S := by
  rw [shift, Finset.mem_map]; constructor
  · rintro ⟨w, hw, rfl⟩; simpa using hw
  · exact fun hz => ⟨z-h, hz, sub_add_cancel _ _⟩

@[simp] theorem card_shift (h : Site) (S : Finset Site) : (shift h S).card = S.card := card_map _

@[simp] theorem shift_zero (S : Finset Site) : shift 0 S = S := by ext; simp

theorem shift_add (h k : Site) (S : Finset Site) : shift (h+k) S = shift k (shift h S) := by
  ext z
  simp only [mem_shift]; rw [show z-(h+k)=z-k-h by abel]

theorem shift_sdiff (h : Site) (S T : Finset Site) : shift h (S \ T) = shift h S \ shift h T := map_sdiff _ _

def leak (S : Finset Site) (h : Site) : ℕ := (shift h S \ S).card

theorem leak_reverse (S : Finset Site) (h : Site) : (S \ shift h S).card = leak S h :=
  card_sdiff_comm (card_shift h S).symm

private theorem sdiff_tri (A B C : Finset Site) : (A\C).card ≤ (A\B).card + (B\C).card := by
  refine (card_le_card (t := (A\B) ∪ (B\C)) ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨ha,hc⟩ := mem_sdiff.mp hx
  by_cases hb : x ∈ B
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hb,hc⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hb⟩)

private theorem leak_add_le (S : Finset Site) (h k : Site) : leak S (h+k) ≤ leak S h + leak S k := by
  rw [leak, shift_add]
  have htri := sdiff_tri (shift k (shift h S)) (shift k S) S
  rwa [←shift_sdiff, card_shift] at htri

@[simp] private theorem leak_neg (S : Finset Site) (h : Site) : leak S (-h) = leak S h := by
  rw [←leak_reverse S h, leak, ←card_shift h (shift (-h) S\S), shift_sdiff, ←shift_add]
  simp

private theorem leak_zsmul (S : Finset Site) (g : Site) (a : ℤ) : leak S (a • g) ≤ a.natAbs * leak S g := by
  have hn (n : ℕ) : leak S (n • g) ≤ n * leak S g := by
    induction n with
    | zero => simp [leak]
    | succ n ih => rw [succ_nsmul, Nat.succ_mul]; exact (leak_add_le ..).trans (Nat.add_le_add_right ih _)
  cases a with
  | ofNat n => simpa using hn n
  | negSucc n => simpa only [negSucc_zsmul, leak_neg, Int.natAbs_negSucc] using hn (n+1)

private theorem endpoint_unique {r t : ℝ} {x y : ℤ}
    (hi : ((x:ℝ)-1)^2+t ≤ r^2) (ho : ¬(x:ℝ)^2+t ≤ r^2)
    (hj : ((y:ℝ)-1)^2+t ≤ r^2) (hp : ¬(y:ℝ)^2+t ≤ r^2) : x=y := by
  have aux {a b : ℤ} (hab : a < b) (hain : ((a:ℝ)-1)^2+t ≤ r^2)
      (haout : ¬(a:ℝ)^2+t ≤ r^2) (hbin : ((b:ℝ)-1)^2+t ≤ r^2) : False := by
    have hle : (a:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast (show a+1 ≤ b by omega)
    have ha : 0 ≤ (a:ℝ) := by push Not at haout; nlinarith
    have hsq := pow_le_pow_left₀ ha (show (a:ℝ) ≤ (b:ℝ)-1 by linarith) 2
    exact haout (by linarith)
  rcases lt_trichotomy x y with hl|he|hg
  · exact (aux hl hi ho hj).elim
  · exact he
  · exact (aux hg hj hp hi).elim

private theorem edge_x (r : ℝ) : leak (disk r) (1,0) ≤ (rows r).card := by
  let T := shift ((1,0):Site) (disk r) \ disk r
  have spec (z : Site) (hz : z ∈ T) : 0 ≤ r ∧ ((z.1:ℝ)-1)^2 + (z.2:ℝ)^2 ≤ r^2 ∧
      ¬ (z.1:ℝ)^2 + (z.2:ℝ)^2 ≤ r^2 := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
    simp only [mem_shift,mem_disk,Prod.fst_sub,Prod.snd_sub,Int.cast_sub,Int.cast_one,
      sub_zero] at h1 h2
    exact ⟨h1.1,h1.2,fun he => h2 ⟨h1.1,he⟩⟩
  apply card_le_card_of_injOn (s := T) Prod.snd
  · intro z hz
    obtain ⟨hr,hi,_⟩ := spec z hz
    exact in_rows hr (by linarith only [hi,sq_nonneg ((z.1:ℝ)-1)])
  · rintro ⟨x,y⟩ hx ⟨w,b⟩ hy rfl
    exact Prod.ext (endpoint_unique (spec _ hx).2.1 (spec _ hx).2.2 (spec _ hy).2.1 (spec _ hy).2.2) rfl

private theorem edge_y (r : ℝ) : leak (disk r) (0,1) ≤ (rows r).card := by
  let T := shift ((0,1):Site) (disk r) \ disk r
  have spec (z : Site) (hz : z ∈ T) : 0 ≤ r ∧ ((z.2:ℝ)-1)^2 + (z.1:ℝ)^2 ≤ r^2 ∧
      ¬ (z.2:ℝ)^2 + (z.1:ℝ)^2 ≤ r^2 := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
    simp only [mem_shift,mem_disk,Prod.fst_sub,Prod.snd_sub,Int.cast_sub,Int.cast_one,
      sub_zero] at h1 h2
    exact ⟨h1.1, by linarith only [h1.2], fun he => h2 ⟨h1.1, by linarith only [he]⟩⟩
  apply card_le_card_of_injOn (s := T) Prod.fst
  · intro z hz
    obtain ⟨hr,hi,_⟩ := spec z hz
    exact in_rows hr (by linarith only [hi,sq_nonneg ((z.2:ℝ)-1)])
  · rintro ⟨x,y⟩ hx ⟨w,b⟩ hy rfl
    exact Prod.ext rfl (endpoint_unique (spec _ hx).2.1 (spec _ hx).2.2 (spec _ hy).2.1 (spec _ hy).2.2)

theorem disk_boundary (h : Site) (r : ℝ) :
    (shift h (disk r) \ disk r).card ≤ (h.1.natAbs+h.2.natAbs) * (2 * ⌈r⌉₊+1) := by
  have he : h.1 • ((1,0):Site) + h.2 • ((0,1):Site) = h := by ext <;> simp
  change leak _ h ≤ _
  calc leak _ h ≤ leak (disk r) (h.1 • ((1,0):Site)) + leak (disk r) (h.2 • ((0,1):Site)) :=
         by simpa only [he] using (leak_add_le (disk r) (h.1 • ((1,0):Site)) (h.2 • ((0,1):Site)))
       _ ≤ h.1.natAbs * leak (disk r) (1,0) + h.2.natAbs * leak (disk r) (0,1) := Nat.add_le_add (leak_zsmul ..) (leak_zsmul ..)
       _ ≤ h.1.natAbs * (rows r).card + h.2.natAbs * (rows r).card := by gcongr <;> first | apply edge_x | apply edge_y
       _ = _ := by rw [←Nat.add_mul,card_rows]

theorem disk_change (h : Site) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (((shift h (disk (R n)) \ disk (R n)).card : ℝ) +
      (disk (R n) \ shift h (disk (R n))).card) ≤ ε * (R n)^2 := by
  let L : ℝ := (h.1.natAbs+h.2.natAbs : ℕ)
  filter_upwards [hR.eventually_ge_atTop 1, hR.eventually_ge_atTop (10*L/ε)] with n h1 h2
  have hk := Nat.ceil_lt_add_one (show 0 ≤ R n by linarith)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hl : ((shift h (disk (R n)) \ disk (R n)).card : ℝ) ≤ L*(2*(⌈R n⌉₊:ℝ)+1) := by
    dsimp [L]; exact_mod_cast disk_boundary h (R n)
  rw [leak_reverse,leak]
  nlinarith only [hl, mul_le_mul_of_nonneg_left (show 2*(⌈R n⌉₊:ℝ)+1 ≤ 5*R n by linarith) hL,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp h2) (show 0 ≤ R n by linarith)]


abbrev Occ := Site × Fin 4

def slots (z : Site) : Finset Occ := univ.map ⟨Prod.mk z,Prod.mk_right_injective z⟩

@[simp] theorem card_slots (z : Site) : (slots z).card = 4 := by simp [slots]

open Classical in
theorem incs_slots (Q : Finset Site) (H : Set Occ) : incs slots Q H =
    ∑ z ∈ Q, ∑ s : Fin 4, if (z,s) ∈ H then 1 else 0 := by
  simp only [incs,slots,card_filter,Finset.sum_map,Function.Embedding.coeFn_mk]

theorem incs_slots_shift (h : Site) (Q : Finset Site) (H' H : Set Occ)
    (he : ∀ z s, (z,s) ∈ H' ↔ (z+h,s) ∈ H) :
    incs slots Q H' = incs slots (shift h Q) H := by
  classical
  simp only [incs_slots,shift,Finset.sum_map,Function.Embedding.coeFn_mk]
  exact sum_congr rfl fun z _ => sum_congr rfl fun s _ => if_congr (he z s) rfl rfl

structure Diagram (I K : Type*) where
  active : Site → Fin 4 → Prop
  ray : Site → Fin 4 → I → K

def ofHot {I K : Type*} (Hot : Site → Prop) (ray : Site → Fin 4 → I → K) : Diagram I K :=
  ⟨fun z _ => Hot z,ray⟩

variable {I K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable [Fintype I] [Nonempty I]

theorem ht_smul (v : Valuation K Γ) (a : K) (x : I → K) : ht v (a • x) = v a * ht v x := by
  apply le_antisymm
  · apply ht_le
    intro i
    simpa only [Pi.smul_apply,smul_eq_mul,map_mul] using mul_le_mul_of_nonneg_left (entry_le v x i) (zero_le : 0 ≤ v a)
  · obtain ⟨i,hi⟩ := attains v x
    simpa only [Pi.smul_apply,smul_eq_mul,map_mul,hi] using entry_le v (a • x) i

private theorem pivot_ne (v : Valuation K Γ) {x : I → K} (hx : x ≠ 0) : x (pivot v x) ≠ 0 := by
  intro h
  have hp := ht_pos v hx
  rw [←pivot_val, h, map_zero] at hp
  exact hp.false

theorem reduced_smul_line (v : Valuation K Γ) {a : K} (ha : a ≠ 0) (x : I → K) :
    ∃ b : IsLocalRing.ResidueField v.integer, b ≠ 0 ∧ reduced v (a • x) = b • reduced v x := by
  by_cases hx : x = 0
  · exact ⟨1, one_ne_zero, by simp [hx]⟩
  let y := a • x
  have hy : y ≠ 0 := smul_ne_zero ha hx
  let p : v.integer := primitive v y (pivot v x)
  have hvp : v (p : K) = 1 := by
    change v (y (pivot v x) / y (pivot v y)) = 1
    rw [v.map_div,pivot_val,show y (pivot v x) = a*x (pivot v x) from rfl,v.map_mul,pivot_val]
    rw [show ht v y = v a * ht v x from ht_smul ..]
    exact div_self (by simpa [ha] using (mul_ne_zero (show v a ≠ 0 by simpa using ha) (ht_pos v hx).ne'))
  have hu : IsUnit p := ((Valuation.integer.integers v).isUnit_iff_valuation_eq_one).2 hvp
  have hprim (i : I) : primitive v y i = p * primitive v x i := by
    apply Subtype.ext
    change (a*x i) / y (pivot v y) = ((a*x (pivot v x))/y (pivot v y)) * (x i / x (pivot v x))
    field_simp [pivot_ne v hx, pivot_ne v hy]
  refine ⟨IsLocalRing.residue v.integer p, (hu.map (IsLocalRing.residue v.integer)).ne_zero, ?_⟩
  funext i
  simpa only [map_mul,Pi.smul_apply,smul_eq_mul,reduced,y] using congrArg (IsLocalRing.residue v.integer) (hprim i)

theorem reduced_test_smul (v : Valuation K Γ) (u : Normal (I := I) v) {a : K} (ha : a ≠ 0) (x : I → K) :
    u.val ⬝ᵥ reduced v (a • x) = 0 ↔ u.val ⬝ᵥ reduced v x = 0 := by
  obtain ⟨b,hb,he⟩ := reduced_smul_line v ha x
  rw [he,dotProduct_smul,smul_eq_mul,mul_eq_zero,or_iff_right hb]

variable [DecidableEq I]

def support (D : Diagram I K) : Set Occ := {p | D.active p.1 p.2}

def hits (D : Diagram I K) (v : Valuation K Γ) (G : (Matrix I I K)ˣ) (u : Normal (I := I) v) : Set Occ :=
  mask v (fun p : Occ => G.val *ᵥ D.ray p.1 p.2) (support D) u

def Good (D : Diagram I K) (v : Valuation K Γ) (G : (Matrix I I K)ˣ) (R : ℕ → ℝ := Nat.cast) : Prop :=
  Gap (fun n => (R n)^2) (fun n => incs slots (disk (R n)) (support D))
    (fun n u => incs slots (disk (R n)) (hits D v G u))

theorem gap_change {α : Type*} (Q W : ℕ → Finset Site) (area : ℕ → ℝ) (U : Set Occ) (M : α → Set Occ)
    (hd : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ((Q n \ W n).card : ℝ) + (W n \ Q n).card ≤ ε*area n)
    (hg : Gap area (fun n => incs slots (Q n) U) (fun n u => incs slots (Q n) (M u))) :
    Gap area (fun n => incs slots (W n) U) (fun n u => incs slots (W n) (M u)) := by
  obtain ⟨c,hc,hgap⟩ := hg
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [hgap,hd (c/16) (by positivity)] with n hn hchange u
  have hI := inc_change slots (W n) (Q n) (M u) (by simp)
  have hT := inc_change slots (Q n) (W n) U (by simp)
  have heq : Classical.decEq Site = (inferInstance : DecidableEq Site) := Subsingleton.elim ..
  rw [heq] at hI hT
  have hi : (incs slots (W n) (M u) : ℝ) ≤ incs slots (Q n) (M u) + 4*(W n \ Q n).card := by exact_mod_cast hI
  have ht' : (incs slots (Q n) U : ℝ) ≤ incs slots (W n) U + 4*(Q n \ W n).card := by exact_mod_cast hT
  have h0 : 0 ≤ ((Q n \ W n).card : ℝ) := by positivity
  linarith only [hi,ht',h0,hchange,hn u]

theorem good_reroot_iff (D D' : Diagram I K) (h : Site) (B : (Matrix I I K)ˣ)
    (hactive : ∀ z s, D'.active z s ↔ D.active (z+h) s)
    (hray : ∀ z s, D'.active z s → ∃ a : K, a ≠ 0 ∧ D'.ray z s = a • (B.val *ᵥ D.ray (z+h) s))
    (v : Valuation K Γ) (G : (Matrix I I K)ˣ) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    Good D' v G R ↔ Good D v (G*B) R := by
  have ht' (n : ℕ) : incs slots (disk (R n)) (support D') = incs slots (shift h (disk (R n))) (support D) :=
    incs_slots_shift h (disk (R n)) _ _ hactive
  have hi (n : ℕ) (u : Normal (I := I) v) : incs slots (disk (R n)) (hits D' v G u) =
      incs slots (shift h (disk (R n))) (hits D v (G*B) u) := by
    apply incs_slots_shift
    intro z s
    change (D'.active z s ∧ u.val ⬝ᵥ reduced v (G.val *ᵥ D'.ray z s) = 0) ↔
      D.active (z+h) s ∧ u.val ⬝ᵥ reduced v ((G*B).val *ᵥ D.ray (z+h) s) = 0
    by_cases hz : D'.active z s
    · obtain ⟨a,ha,he⟩ := hray z s hz
      simp only [hz,(hactive z s).1 hz,true_and,he,mulVec_smul,mulVec_mulVec,Units.val_mul,reduced_test_smul v u ha]
    · simp [hz,mt (hactive z s).2 hz]
  unfold Good
  simp only [ht',hi]
  constructor
  · exact gap_change _ _ _ _ _ (disk_change h R hR)
  · exact gap_change _ _ _ _ _ (fun ε hε => by simpa only [add_comm] using disk_change h R hR ε hε)


theorem good_nat_reroot_iff (D D' : Diagram I K) (h : Site) (B : (Matrix I I K)ˣ)
    (hactive : ∀ z s, D'.active z s ↔ D.active (z+h) s)
    (hray : ∀ z s, D'.active z s → ∃ a : K, a ≠ 0 ∧ D'.ray z s = a • (B.val *ᵥ D.ray (z+h) s))
    (v : Valuation K Γ) (G : (Matrix I I K)ˣ) : Good D' v G ↔ Good D v (G*B) :=
  good_reroot_iff D D' h B hactive hray v G (Nat.cast : ℕ → ℝ) tendsto_natCast_atTop_atTop

theorem homothetic_of_good (D : Diagram I K) (hD : ∀ z s, D.active z s → D.ray z s ≠ 0)
    (v : Valuation K Γ) (F G : (Matrix I I K)ˣ) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hF : Good D v F R) (hG : Good D v G R) :
    ∃ a : K, a ≠ 0 ∧ ∀ x : I → K, ht v (G.val *ᵥ x) = v a * ht v (F.val *ᵥ x) := by
  exact charts_homothetic v slots (fun n => disk (R n)) (fun p : Occ => D.ray p.1 p.2)
    (support D) (fun p hp => hD p.1 p.2 hp) F G (fun n => (R n)^2)
    ((hR.eventually_ge_atTop 1).mono fun n hn => by exact sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hn)) hF hG

private theorem measurable_incs {Ω : Type*} [MeasurableSpace Ω] (Q : Finset Site) (H : Ω → Set Occ)
    (hh : ∀ z s, MeasurableSet {ω | (z,s) ∈ H ω}) : Measurable fun ω => (incs slots Q (H ω) : ℝ) := by
  classical
  have hm : Measurable fun ω => incs slots Q (H ω) := by
    simp only [incs_slots]
    apply Finset.measurable_sum
    intro z _
    apply Finset.measurable_sum
    intro s _
    exact Measurable.ite (hh z s) measurable_const measurable_const
  exact (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hm

theorem good_measurable {Ω : Type*} [MeasurableSpace Ω] [Countable K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (D : Ω → Diagram I K)
    (hactive : ∀ z s, MeasurableSet {ω | (D ω).active z s})
    (hray : ∀ z s i, Measurable fun ω => (D ω).ray z s i)
    (v : Valuation K Γ) (G : (Matrix I I K)ˣ) (R : ℕ → ℝ := Nat.cast) :
    MeasurableSet {ω | Good (D ω) v G R} := by
  let _ : Countable (IsLocalRing.ResidueField v.integer) := (IsLocalRing.residue_surjective (R := v.integer)).countable
  apply measurableSet_gap (fun n => (R n)^2) (fun _ => sq_nonneg _) _ _
  · exact fun n => measurable_incs _ _ hactive
  · intro n u
    apply measurable_incs
    intro z s
    let T : Set (I → K) := {x | u.val ⬝ᵥ reduced v (G.val *ᵥ x) = 0}
    have hm := measurable_pi_lambda _ (hray z s)
    exact (hactive z s).inter (hm T.to_countable.measurableSet)

theorem good_ofHot_measurable {Ω : Type*} [MeasurableSpace Ω] [Countable K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (Hot : Ω → Site → Prop) (ray : Ω → Site → Fin 4 → I → K)
    (hh : ∀ z, MeasurableSet {ω | Hot ω z}) (hr : ∀ z s i, Measurable fun ω => ray ω z s i)
    (v : Valuation K Γ) (G : (Matrix I I K)ˣ) (R : ℕ → ℝ := Nat.cast) :
    MeasurableSet {ω | Good (ofHot (Hot ω) (ray ω)) v G R} :=
  good_measurable (fun ω => ofHot (Hot ω) (ray ω)) (fun z _ => hh z) hr v G R

end
end Erdos101.RerootGap30
