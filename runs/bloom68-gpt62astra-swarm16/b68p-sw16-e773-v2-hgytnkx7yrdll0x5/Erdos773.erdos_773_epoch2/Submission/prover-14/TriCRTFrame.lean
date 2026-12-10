import Submission.TriCRTPackets

/-! Build the signed CRT row from the actual frame, and reindex its compactly
supported lattice sum on ALL v via integral saturation of the plane. -/
namespace Erdos773.TriCRT
open Finset
open scoped BigOperators
noncomputable section

def d₁ (m n : ℤ) := m^2-n^2
def d₂ (m n : ℤ) := 2*m*n
def d₃ (m n : ℤ) := m^2+n^2
def P₁ (m n : ℤ) (v : ℤ × ℤ) := m*v.1+n*v.2
def P₂ (m n : ℤ) (v : ℤ × ℤ) := n*v.1-m*v.2
def P₃ (m n : ℤ) (v : ℤ × ℤ) := m*v.1-n*v.2

theorem frame_coprime {m n : ℤ} (hc : IsCoprime m n) (ho : Odd (d₃ m n)) :
    (d₁ m n).natAbs.Coprime (d₂ m n).natAbs ∧ (d₁ m n).natAbs.Coprime (d₃ m n).natAbs ∧
      (d₂ m n).natAbs.Coprime (d₃ m n).natAbs := by
  have h := Int.odd_iff.mp ho
  rw [d₃, sq, sq, Int.add_emod, Int.mul_emod m m, Int.mul_emod n n] at h
  have pm : m%2=0 ∧ n%2=1 ∨ m%2=1 ∧ n%2=0 := by
    rcases Int.emod_two_eq_zero_or_one m with hm|hm <;> rcases Int.emod_two_eq_zero_or_one n with hn|hn <;>
      simp_all
  have H : PythagoreanTriple (d₁ m n) (d₂ m n) (d₃ m n) ∧ (d₁ m n).gcd (d₂ m n) = 1 :=
    PythagoreanTriple.coprime_classification.mpr ⟨m,n,Or.inl ⟨rfl,rfl⟩,Or.inl rfl,
      Int.isCoprime_iff_gcd_eq_one.mp hc,pm⟩
  exact ⟨H.2,H.1.symm.coprime_of_coprime (by simpa [Int.gcd_comm] using H.2),H.1.coprime_of_coprime H.2⟩

structure PrimitiveFrame where
  m : ℤ
  n : ℤ
  cop : IsCoprime m n
  odd : Odd (d₃ m n)
  first_ne : d₁ m n ≠ 0
  second_ne : d₂ m n ≠ 0

namespace PrimitiveFrame
variable (F : PrimitiveFrame)
lemma third_ne : d₃ F.m F.n ≠ 0 := by have h := Int.odd_iff.mp F.odd; omega
private def orient (z : ℤ) (hz : z ≠ 0) : ℤˣ :=
  (Int.isUnit_iff_natAbs_eq.mpr (Int.natAbs_sign_of_ne_zero hz)).unit
private lemma orient_spec (z : ℤ) (hz : z ≠ 0) : (orient z hz:ℤ)*z.natAbs=z := by
  rw [orient, IsUnit.unit_spec, Int.sign_mul_natAbs]

/-- Plane signs are (+,+,−) on the *signed* frame determinants. -/
def row : Row where
  a := (d₁ F.m F.n).natAbs
  b := (d₂ F.m F.n).natAbs
  c := (d₃ F.m F.n).natAbs
  ha := by simpa using F.first_ne
  hb := by simpa using F.second_ne
  hc := by simpa using F.third_ne
  ab := (frame_coprime F.cop F.odd).1
  ac := (frame_coprime F.cop F.odd).2.1
  bc := (frame_coprime F.cop F.odd).2.2
  e₁ := orient _ F.first_ne
  e₂ := orient _ F.second_ne
  e₃ := -orient _ F.third_ne

@[simp] lemma weights : F.row.w₁ = d₁ F.m F.n ∧ F.row.w₂ = d₂ F.m F.n ∧ F.row.w₃ = -d₃ F.m F.n :=
  ⟨orient_spec _ F.first_ne,orient_spec _ F.second_ne,by simp only [row, Row.w₃, Units.val_neg, neg_mul, orient_spec]⟩

private def plane := {p : ℤ × ℤ × ℤ | F.row.form p.1 p.2.1 p.2.2 = 0}
private def coords (v : ℤ × ℤ) : F.plane :=
  ⟨(P₁ F.m F.n v,P₂ F.m F.n v,P₃ F.m F.n v),by
    simp only [plane,Set.mem_ofPred_eq,Row.form, F.weights.1,F.weights.2.1,F.weights.2.2,
      d₁,d₂,d₃,P₁,P₂,P₃]; ring⟩

private def liftEquiv : (ℤ × ℤ) ≃ F.plane := by
  apply Equiv.ofBijective F.coords
  have H (p : F.plane) : ∃! v, F.coords v = p := by
    obtain ⟨⟨x,y,z⟩,hp⟩ := p
    change F.row.form x y z=0 at hp
    simp only [Row.form,F.weights.1,F.weights.2.1,F.weights.2.2, d₁,d₂,d₃] at hp
    have hh := FlatTailCRT.plane_unique_lift F.cop F.odd (x:=x) (y:=y) (z:=z) (by linarith)
    obtain ⟨w,hw,hu⟩ := hh
    refine ⟨w, Subtype.ext (Prod.ext hw.1 (Prod.ext hw.2.1 hw.2.2)), fun v hv => hu v ?_⟩
    have he := congrArg Subtype.val hv
    exact ⟨congrArg Prod.fst he, congrArg (fun p => p.2.1) he, congrArg (fun p => p.2.2) he⟩
  exact ⟨fun x y h => (H (F.coords y)).unique h rfl, fun y => (H y).exists⟩

/-- Every v in ℤ² is counted with counting measure. No undocumented extra mask
on v, no multiplicity, and no congruence besides the plane equation. -/
theorem lattice_eq_plane (S : Finset ℤ) (f g h : ℤ → ℂ)
    (hf : ∀ x ∉ S, f x=0) (hg : ∀ x ∉ S, g x=0) (hh : ∀ x ∉ S, h x=0) :
    (∑' v : ℤ × ℤ, f (P₁ F.m F.n v) * g (P₂ F.m F.n v) * h (P₃ F.m F.n v)) =
      F.row.planeSum S f g h := by
  let G (p : ℤ × ℤ × ℤ) := f p.1 * g p.2.1 * h p.2.2
  calc
    _ = ∑' p : F.plane, G p := F.liftEquiv.tsum_eq (fun p : F.plane => G p)
    _ = ∑' p : ℤ × ℤ × ℤ, F.plane.indicator G p := tsum_subtype _ G
    _ = ∑ p ∈ S ×ˢ (S ×ˢ S), F.plane.indicator G p := by
      apply tsum_eq_sum; rintro ⟨x,y,z⟩ hp
      simp only [mem_product] at hp
      by_cases hx : x∈S <;> by_cases hy : y∈S <;> by_cases hz : z∈S <;>
        simp_all [G]
    _ = _ := by
      classical
      unfold Row.planeSum; simp only [Fintype.sum_prod_type, Row.qform, Row.mon, Finset.sum_product,
        Set.indicator_apply, plane, Set.mem_ofPred_eq,G]
      let U (x y z : ℤ) := if F.row.form x y z = 0 then f x * g y * h z else 0
      change (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, U x y z) = ∑ x : S, ∑ y : S, ∑ z : S, U x y z
      rw [← sum_coe_sort S (fun x => ∑ y ∈ S, ∑ z ∈ S, U x y z)]
      apply sum_congr rfl; intro x _
      rw [← sum_coe_sort S (fun y => ∑ z ∈ S, U x y z)]
      apply sum_congr rfl; intro y _; exact (sum_coe_sort S (U x y)).symm

end PrimitiveFrame
end
end Erdos773.TriCRT
