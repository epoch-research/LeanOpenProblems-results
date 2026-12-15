import Submission.Two
import Submission.Separate
import Submission.Separated
import Submission.Pencil

/-! # The pencil forced by a sharp rank bound

A family of orthogonality constraints which costs only one independent equation,
while its generic section has the full possible dimension, must have a fixed core.
-/
noncomputable section
namespace Erdos1083
open Module

variable {K L I J : Type} [Field K] [Field L] [Fintype I] [Fintype J]
    {F : Subfield K} {B : LinearMap.BilinForm K (I → K)}
    {A : Plane I K} {x : I → K}

lemma sendB_over (φ : K →+* L) (hb : BOver F B) : BOver (F.map φ) (sendB φ B) := by
  classical
  rw [BOver_of_basis] at *
  have e (i : I) : φ ∘ Pi.basisFun K I i = Pi.basisFun L I i := by
    funext j; simp [Pi.single_apply, apply_ite φ]
  intro i j
  rw [← e i, ← e j, sendB_apply]
  exact Subfield.mem_map.mpr ⟨_,hb i j,rfl⟩

open scoped Classical in
lemma vals_map (φ : K →+* L) (x : I → K) : vals (φ ∘ x) = (vals x).image φ := by
  ext; simp [Finset.mem_image]

open scoped Classical in
lemma entries_map (φ : K →+* L) (M : J → I → K) :
    entries (fun j => φ ∘ M j) = (entries M).image φ :=
  vals_map φ (fun ij : J × I => M ij.1 ij.2)

open scoped Classical in
lemma Fixes.rk {σ : K →+* K} (h : Fixes F σ) (s : Finset K) :
    Erdos1083.rk F (s.image σ) = Erdos1083.rk F s := by
  simpa only [FreeLinear.map_fixed h] using rk_map σ F s

variable [CharZero K] [Uncountable K]

private lemma copy_closure [Algebra K L] [IsAlgClosed L] [IsAlgClosure K L]
    (hc : Countable F) (hf : acl F = F) (x : L)
    (h : ∀ τ, Fixes (F.map (algebraMap K L)) τ → τ x = x) :
    x ∈ F.map (algebraMap K L) := by
  classical
  let φ := algebraMap K L
  let G := F.map φ
  have : Uncountable L := φ.injective.uncountable
  have cg : Countable G := (FreeLinear.scalar_surj φ F).countable
  have hx : x ∈ acl G := by
    obtain ⟨σ, hσ, e⟩ := fresh_copy cg {x} {x}
    rw [Finset.image_singleton, h σ hσ, show rk (adj G {x}) {x} = 0 from
      rk_zero.mpr (fun _ hm => le_acl _ (mem_adj hm))] at e
    exact rk_zero.mp e.symm _ (Finset.mem_singleton_self _)
  by_contra hn
  obtain ⟨σ,hσ,hne⟩ := FreeLinear.movable_map (L := L) (G := F) hf x hx hn
  exact hne (h σ hσ)

/-- A tight, nonconstant family has a codimension-one fixed subspace. -/
theorem core_of_tight (hc : Countable F) (hf : acl F = F)
    (hb : BOver F B) (hs : B.IsSymm) (hn : B.Nondegenerate)
    (p : Chart A J) (hx : x ∈ ann B A) (hnx : x ∉ ann B (hull F A))
    (ha : 2 ≤ rk F (entries p.vec))
    (hdim : 2 * finrank K A + 4 ≤ Fintype.card I ∨
      (2 * finrank K A + 2 ≤ Fintype.card I ∧
        finrank K (A ⊓ ann B A : Plane I K) + 3 ≤ finrank K A))
    (ht : rk F (vals x) + finrank K A = Fintype.card I + 1 ∨
      (B x x = 0 ∧ rk F (vals x) + finrank K A = Fintype.card I))
    (hcnd : rk (adj F (entries p.vec)) (vals x) + 1 = rk F (vals x)) :
    ∃ D : Plane I K, DefOver F D ∧ D ≤ A ∧ finrank K D + 1 = finrank K A := by
  classical
  let L := AlgebraicClosure K
  let φ := algebraMap K L
  let G := F.map φ
  have : Uncountable L := φ.injective.uncountable
  have cg : Countable G := (FreeLinear.scalar_surj φ F).countable
  have closed := copy_closure (L := L) hc hf
  have hb' := sendB_over φ hb
  obtain ⟨q, hq⟩ := p.lift φ
  have hq' : entries q.vec = (entries p.vec).image φ := by rw [hq, entries_map]
  have hx' : φ ∘ x ∈ ann (sendB φ B) (send φ A) := by
    rw [← send_ann φ hn]; exact send_mem φ hx
  obtain ⟨σ, hσ, hfr, hmem, hp⟩ := two_copies cg hb' (sendB_symm φ hs) (sendB_nd φ hn) q hx'
    (by rw [hq',rk_map]; exact ha)
    (by rw [← send_ann φ hn, ← send_inf, send_finrank, send_finrank]; exact hdim)
    (by rw [sendB_apply, send_finrank, vals_map, rk_map]; simpa using ht)
    (by rw [hq', ← adj_map, vals_map, rk_map, rk_map]; exact hcnd)
  have hsp : Apart G (entries q.vec) ((entries q.vec).image σ) := by
    refine ⟨cg,?_,hfr⟩
    rw [hq', show G = F.map φ from rfl, ← adj_map]
    exact FreeLinear.movable_map hf
  have bad (h : DefOver G (send φ A ⊔ send σ (send φ A))) : False := by
    obtain ⟨D, hd, he⟩ := h.descend (φ := φ) (F := F)
    have hd' : A ≤ D := (send_le_send φ).mp (he.symm ▸ le_sup_left)
    apply hnx
    apply ann_anti B (hull_le hd hd')
    rw [← he, mem_ann] at hmem
    intro y hy
    apply φ.injective
    rw [← sendB_apply, map_zero]
    exact hmem _ (send_mem φ hy)
  rcases hp with hp | ⟨he, hp⟩
  · rcases (uniform_orbit q hσ closed hsp).pencil hp with hc | hc
    · obtain ⟨D, hd, he⟩ := hc.descend (φ := φ) (F := F)
      refine ⟨D, hd, (send_le_send φ).mp (by rw [he]; exact inf_le_left), ?_⟩
      have ht' := Submodule.finrank_sup_add_finrank_inf_eq (send φ A) (send σ (send φ A))
      rw [hp, ← he, send_finrank σ] at ht'
      simp only [send_finrank] at ht'
      omega
    · exact (bad hc).elim
  · exact (bad (UniformOrbit.orthogonal hσ closed (sendB_symm φ hs) (sendB_nd φ hn)
      (uniform_perp q hσ hb' hsp hp) he)).elim

end Erdos1083
