import Submission.Proof.MesoPackPartition
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Mesoscopic packing of physical unit triples (Mesoscopic Seed Amplification §1)

`MesoPack.packing` is uniform in the numerical table and in the ambient pin
bound `n`. `MesoPack.packing_at_scale` exposes the trade-off before choosing
constants. There is no minimum-degree or density assumption on the input.
-/
namespace MesoPack
noncomputable section
open Finset
open scoped Classical

/-- Cardinality rather than an address count: a nonempty child's mass pays
for its entry in the family. The multiplicative form also works at mass zero. -/
theorem Pieces.count {E V : Type*} {key : E → Finset V} {s : Finset E} {m d v l : ℝ}
    (P : Pieces key s m d v l) : (P.sets.card : ℝ)*m ≤ s.card := by
  have h : ∑ t ∈ P.sets, (t.card : ℝ) ≤ s.card := by
    have eq : (P.sets.biUnion id).card = ∑ t ∈ P.sets, t.card := card_biUnion P.disjoint
    rw [← Nat.cast_sum, ← eq]
    exact Nat.cast_le.mpr (card_le_card (by
      intro e he; obtain ⟨t,ht,he⟩ := mem_biUnion.mp he; exact P.subset t ht he))
  exact (by simpa using P.sets.card_nsmul_le_sum _ _ P.size : (P.sets.card:ℝ)*m ≤ _).trans h

/-- A family of actual child tables, with the original pin labels and ordered
keys. Only the marked **site lists** must be disjoint. -/
structure Table.Packs (T : Table) (n k : ℕ) (a b B ξ : ℝ) (family : Finset Table) : Prop where
  sites_subset : ∀ U ∈ family, U.sites ⊆ T.sites
  pins_subset : ∀ U ∈ family, U.pins ⊆ T.pins
  inherited : ∀ U ∈ family, U.w = T.w
  exactly_used : ∀ U ∈ family, U.pins = used U.key U.sites
  disjoint : (family : Set Table).PairwiseDisjoint Table.sites
  pins_le : ∀ U ∈ family, (U.pins.card : ℝ) ≤ B*k
  marks_ge : ∀ U ∈ family, a*(k:ℝ)^2 ≤ U.sites.card
  deg_ge : ∀ U ∈ family, ∀ p ∈ U.pins, b*k ≤ degree U.key U.sites p
  missed : ((T.sites \ family.biUnion Table.sites).card : ℝ) ≤ ξ*(n:ℝ)^2
  count_le : (family.card : ℝ)*(a*(k:ℝ)^2) ≤ (n:ℝ)^2

/-- All restrictions of a given piece family. -/
def Pieces.tables {T : Table} {m d v l : ℝ} (P : Pieces T.key T.sites m d v l) : Finset Table :=
  P.sets.attach.image P.child

/-- Realize pieces as a finite family of physical restrictions, preserving the entire ledger. -/
theorem Pieces.realize {T : Table} {n k : ℕ} {a b B ξ l : ℝ} (hn : T.pins.card ≤ n)
    (P : Pieces T.key T.sites (a*(k:ℝ)^2) (b*k) (B*k) l) (hl : l ≤ ξ*(n:ℝ)^2) :
    T.Packs n k a b B ξ P.tables := by
  let F := P.tables
  change T.Packs n k a b B ξ F
  have fromF {U : Table} (hU : U ∈ F) : ∃ t : P.sets, P.child t = U := by
    obtain ⟨t,_,ht⟩ := mem_image.mp hU; exact ⟨t,ht⟩
  have hi : Function.Injective P.child := fun _ _ e => Subtype.ext (congrArg Table.sites e)
  have eq : F.biUnion Table.sites = P.sets.biUnion id := by
    ext z; constructor
    · intro h; obtain ⟨U,hU,hz⟩ := mem_biUnion.mp h; obtain ⟨t,rfl⟩ := fromF hU
      exact mem_biUnion.mpr ⟨t.val,t.property,hz⟩
    · intro h; obtain ⟨t,ht,hz⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem P.child (mem_attach _ ⟨t,ht⟩),hz⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro U hU; obtain ⟨t,rfl⟩ := fromF hU; exact P.subset _ t.property
  · intro U hU; obtain ⟨t,rfl⟩ := fromF hU; exact T.used_subset (P.subset _ t.property)
  · intro U hU; obtain ⟨t,rfl⟩ := fromF hU; rfl
  · intro U hU; obtain ⟨t,rfl⟩ := fromF hU; rfl
  · intro U hU V hV hn; obtain ⟨s,rfl⟩ := fromF hU; obtain ⟨t,rfl⟩ := fromF hV
    exact P.disjoint s.property t.property (fun e => hn (congrArg P.child (Subtype.ext e)))
  · intro U hU; obtain ⟨t,rfl⟩ := fromF hU; exact P.width_le _ t.property
  · intro U hU; obtain ⟨t,rfl⟩ := fromF hU; exact P.size _ t.property
  · intro U hU; obtain ⟨t,rfl⟩ := fromF hU; exact P.minimum _ t.property
  · rw [eq]; exact P.missed.trans hl
  · rw [show F.card=P.sets.card by simp [F,Pieces.tables,card_image_of_injective _ hi]]
    exact P.count.trans (by exact_mod_cast T.sites_le.trans (Nat.pow_le_pow_left hn 2))

/-- Exact effective choice at every scale `1 ≤ k ≤ n` and for every real
trade-off `H ≥ 1`. Open sparse bins, wide bins and peeling are charged at
most `k/H` per visit; the wall costs `65 n²/k` independently of `H`. -/
theorem packing_at_scale (T : Table) {n k : ℕ} (hn : T.pins.card ≤ n) (hk : 0 < k) (hkn : k ≤ n)
    (H : ℝ) (hH : 1 ≤ H) : ∃ family, T.Packs n k (1/(2*H^2)) (1/(2*H^3)) H (65/k + 66/H) family := by
  have Hpos : 0 < H := zero_lt_one.trans_le hH
  have Kpos : (0:ℝ) < k := Nat.cast_pos.mpr hk
  obtain ⟨f,hf⟩ := T.profile hn hk hkn
  let c := (k:ℝ)/H
  let b := 1/(2*H^3)
  have price : (k:ℝ)^2 ≤ c * (H*k) := by dsimp [c]; field_simp; rfl
  have bc : b*k ≤ c := by
    dsimp [b,c]; rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) Hpos]
    have hc : H ≤ 2*H^3 := by nlinarith [mul_self_nonneg (H-1),mul_nonneg Hpos.le (sq_nonneg (H-1))]
    exact mul_le_mul_of_nonneg_left hc Kpos.le
  obtain ⟨P⟩ := finite_pack T.key T.sites T.sparse (T.bin f) (T.bin_subset f) (fun _ _ => T.bin_disjoint f)
    c (b*k) (H*k) ((k:ℝ)^2) c (div_nonneg Kpos.le Hpos.le) (by dsimp [b]; positivity) le_rfl bc
    (fun j => by exact_mod_cast hf.cap j) price
  have hm : c^2-(b*k)*(H*k) = 1/(2*H^2)*(k:ℝ)^2 := by dsimp [b,c]; field_simp; ring
  rw [hm,T.outside_bins] at P
  refine ⟨P.tables,Pieces.realize hn P ?_⟩
  let v := ∑ i, ((used T.key (T.bin f i)).card : ℝ)
  have hv : v*(k:ℝ) ≤ 66*(n:ℝ)^2 := by dsimp [v]; exact_mod_cast hf.visits
  have hw : ((T.wallSites (HamPartition.wall f)).card : ℝ)*k ≤ 65*(n:ℝ)^2 := by exact_mod_cast hf.wall_cost
  rw [add_mul]; apply add_le_add
  · rw [div_mul_eq_mul_div,le_div_iff₀ Kpos]; exact hw
  · change ((k:ℝ)/H)*v ≤ 66/H*(n:ℝ)^2
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right Hpos,mul_comm (k:ℝ)]; exact hv

/-- Uniform constants; no dependence on table, pin count, or scale. -/
def scaleFloor (ξ : ℝ) : ℕ := max 1 ⌈131/ξ⌉₊

theorem packing_effective {ξ : ℝ} (hξ : 0 < ξ) (T : Table) {n k : ℕ}
    (hn : T.pins.card ≤ n) (hk : scaleFloor ξ ≤ k) (hkn : k ≤ n) :
    ∃ family, T.Packs n k (1/(2*(scaleFloor ξ:ℝ)^2)) (1/(2*(scaleFloor ξ:ℝ)^3)) (scaleFloor ξ) ξ family := by
  let H : ℝ := scaleFloor ξ
  have H1 : 1 ≤ H := by dsimp [H,scaleFloor]; exact_mod_cast (le_max_left 1 ⌈131/ξ⌉₊)
  have hp : 0 < H := zero_lt_one.trans_le H1
  have hK : H ≤ k := by dsimp [H]; exact_mod_cast hk
  have hbudget : 131/ξ ≤ H := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  obtain ⟨F,P⟩ := packing_at_scale T hn (by exact_mod_cast hp.trans_le hK) hkn H H1
  refine ⟨F,{ P with missed := P.missed.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) }⟩
  calc 65/(k:ℝ)+66/H ≤ 65/H+66/H := add_le_add (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 65) hp hK) le_rfl
       _ = 131/H := by ring
       _ ≤ ξ := (div_le_iff₀ hp).mpr (by linarith only [(div_le_iff₀ hξ).mp hbudget])

/-- **Mesoscopic marked-site packing**. The scale may grow with `n`.
The stronger `packing_effective` even allows `k ≤ n`. -/
theorem packing (ξ : ℝ) (hξ : 0 < ξ) : ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∃ B > (0:ℝ), ∃ k₀ : ℕ,
    ∀ (T : Table) (n k : ℕ), T.pins.card ≤ n → k₀ ≤ k → k ≤ n/2 → ∃ family, T.Packs n k a b B ξ family := by
  have h : (0:ℝ) < scaleFloor ξ := by exact_mod_cast (show 0 < scaleFloor ξ from lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))
  exact ⟨_,by positivity,_,by positivity,_,h,scaleFloor ξ,fun T _ _ hn hk hkn => packing_effective hξ T hn hk (by omega)⟩

end
end MesoPack
