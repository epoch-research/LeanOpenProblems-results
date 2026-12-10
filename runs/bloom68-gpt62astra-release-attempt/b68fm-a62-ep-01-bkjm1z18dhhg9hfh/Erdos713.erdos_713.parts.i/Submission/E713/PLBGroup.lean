import Submission.E713.PLBMatching

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Commutativity of the repaired group. Each retained row has, uniformly,
more than half the group as commuting partners. Thus its centralizer is
the whole group, and the center in turn is the whole group. -/
noncomputable section
open scoped Classical
open Erdos713Partial.Prism.Repair
namespace Erdos713Partial.Prism.PLB

private lemma top_of_large_image {A K : Type} [Finite K] [Group K] (H : Subgroup K)
    (f : A ↪ K) (mem : ∀ a, f a ∈ H) (large : Nat.card K < 2 * Nat.card A) : H = ⊤ := by
  have hc := Nat.card_le_card_of_injective (fun a ↦ (⟨f a,mem a⟩ : H))
    (fun _ _ eq ↦ f.injective (congrArg Subtype.val eq))
  by_contra ne
  have hind : 2 ≤ H.index := H.one_lt_index_of_ne_top ne
  have hle : 2 * Nat.card A ≤ Nat.card K :=
    (Nat.mul_le_mul hind hc).trans_eq H.index_mul_card
  exact large.not_ge hle

structure Fits {X : Type} [Fintype X] (c : Chart X) (t : Table X) (b : Base X)
    (I : Finset X) (ε δ : ℝ) : Prop where
  keep_eq : c.keep = (I : Set X)
  lower : I.card ≤ Nat.card c.K
  upper : (Nat.card c.K : ℝ) ≤ (I.card : ℝ)/(1-2*δ)
  law : ∀ x ∈ I, ∀ y, Live t b I ε x y → c.law t b x y

lemma finite_chart {X : Type} [Fintype X] [Nonempty X] {t : Table X} {b : Base X}
    {I : Finset X} {ε θ δ : ℝ} (B : Budget t b I ε θ δ) :
    ∃ c : Chart X, Fits c t b I ε δ := by
  obtain ⟨K,grp,fin,φ,hlo,hhi,hm⟩ := repaired_rows B
  let P := perm t b
  have hI : 0 < (I.card : ℝ) := Nat.cast_pos.mpr B.nonempty.card_pos
  have hK : (Nat.card K : ℝ) < (3/2)*(I.card : ℝ) := by
    apply hhi.trans_lt ((div_lt_iff₀ (by linarith [B.small] : 0 < 1-2*δ)).mpr ?_)
    have := mul_lt_mul_of_pos_right (show (1 : ℝ) < (3/2)*(1-2*δ) by linarith [B.small]) hI
    linarith only [this]
  have central (x : ↥I) : φ x ∈ Subgroup.center K := by
    let A := {y // Live t b I ε x y}
    let idx (a : A) : ↥I := ⟨a.val, a.property.1⟩
    let f : A ↪ K := ⟨fun a ↦ φ (idx a), fun a a' eq ↦
      Subtype.ext (congrArg (fun y : ↥I ↦ (y : X)) (φ.injective eq))⟩
    have mem (a : A) : f a ∈ Subgroup.centralizer ({φ x} : Set K) := by
      let y := idx a
      let z : ↥I := ⟨P x y, a.property.2.1⟩
      have hit := a.property.2.2
      have xy := hm x y z (hit.xy.trans B.close)
      have he : P x y = P y x := perm_comm t b hit.dom.1
      have hy : (hamming X).d (P y * P x) (P z) ≤ δ := by
        change (hamming X).d (P y * P x) (P (P x y)) ≤ δ
        rw [he]; exact hit.yx.trans B.close
      exact Subgroup.mem_centralizer_singleton_iff.mpr ((hm y x z hy).trans xy.symm)
    have large : Nat.card K < 2 * Nat.card A := by
      have hk := B.live_size x.property
      have ha := mul_lt_mul_of_pos_right (show (3/4:ℝ) < 1-δ by linarith [B.small]) hI
      change (1-δ)*(I.card : ℝ) ≤ Nat.card A at hk
      exact_mod_cast (show (Nat.card K : ℝ) < 2 * Nat.card A by linarith only [hK,ha,hk])
    have top := top_of_large_image _ f mem large
    apply Subgroup.mem_center_iff.mpr; intro k
    apply Subgroup.mem_centralizer_singleton_iff.mp
    rw [top]; trivial
  have largeI : Nat.card K < 2 * Nat.card ↥I := by
    have hcard : Nat.card ↥I = I.card := by simp [Nat.card_eq_fintype_card]
    rw [hcard]; exact_mod_cast (show (Nat.card K : ℝ) < 2 * I.card by linarith only [hK,hI])
  have center := top_of_large_image _ φ central largeI
  have comm (x y : K) : x * y = y * x := Subgroup.mem_center_iff.mp
    (show y ∈ Subgroup.center K by rw [center]; trivial) x
  let : CommGroup K := {grp with mul_comm := comm}
  let F (x : X) := if hx : x ∈ I then φ ⟨x,hx⟩ else 1
  have val {x : X} (hx : x ∈ I) : F x = φ ⟨x,hx⟩ := dif_pos hx
  let c : Chart X := {
    K := Additive K, grp := inferInstance, fin := inferInstance, keep := I,
    f := fun x ↦ Additive.ofMul (F x), inj := by
      intro x hx y hy eq
      have he : F x = F y := Additive.ofMul.injective eq
      rw [val hx,val hy] at he
      exact congrArg Subtype.val (φ.injective he) }
  refine ⟨c,rfl,hlo,hhi,?_⟩
  intro x hx y hy
  change F (P x y) = F x * F y
  rw [val hy.2.1, val hx, val hy.1]
  exact (hm ⟨x,hx⟩ ⟨y,hy.1⟩ ⟨_,hy.2.1⟩ (hy.2.2.xy.trans B.close)).symm

end Erdos713Partial.Prism.PLB
