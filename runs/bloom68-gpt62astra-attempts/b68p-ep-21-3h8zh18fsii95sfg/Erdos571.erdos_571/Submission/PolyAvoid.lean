import Submission.PolyCompact
import Submission.PolyRows
import Submission.PolyRank

/-! A polynomial incidence graph avoiding a sufficiently large clean power. -/
namespace TurEx
open _root_.TurEx.Poly

theorem poly_avoid (T : Seed) (ha : 0 < T.a) (hab : T.a ≤ T.b) :
    ∃ t : ℕ, 0 < t ∧ ∃ f : Polys Over2 T.b T.a, ¬ (T.power t).Occ (incGraph f) := by
  classical
  by_contra! all
  let s := T.b * Fintype.card T.R + 1
  let m := s * T.b
  let p := family T.b T.a m
  obtain ⟨K,_,_,c,v,hc,hv⟩ := wide_model T p (fun t ht c ↦ all t ht (specialize p c))
  obtain ⟨u₀⟩ : Nonempty T.U := Fintype.card_pos_iff.mp ha
  -- Just one fixed nonroot gives uncountably many distinct tagged b-tuples.
  let Y : ℝ ↪ IncV K T.b T.a := (Function.Embedding.sectL ℝ u₀).trans
    (Function.Embedding.inr.trans v)
  let y : ℝ ↪ Bool × (Fin T.b → K) := Y.trans ⟨_,tag_coords_inj hab⟩
  obtain ⟨L,U,hL,hU,hi,hm⟩ := fresh_coordinates hc y s
  let enum : L ≃ Fin s := Fintype.equivFinOfCardEq (by simpa using hL)
  let label : Fin s ↪ ℝ := enum.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let g : (T.power s).V ↪ IncV K T.b T.a := ⟨fun x ↦ v (relabel label x),
    v.injective.comp (Function.injective_id.sumMap (label.injective.prodMap Function.injective_id))⟩
  have adj (e : (T.power s).E) : (incGraph (specialize p c)).Adj
      (g ((T.power s).left e)) (g ((T.power s).right e)) := by
    obtain ⟨i,e⟩ := e
    have eqpin (w : T.V) : relabel label (pin i w) = atCopy (label i) w := by
      unfold pin atCopy; split <;> rfl
    change (incGraph (specialize p c)).Adj (v (relabel label (pin i (T.left e))))
      (v (relabel label (pin i (T.right e))))
    simpa only [eqpin] using hv (label i) e
  -- All coordinate entries in these s copies; roots contribute only once.
  let S := Finset.univ.image (fun z : PV T s × Fin T.b ↦ coords hab (g z.1) z.2)
  have memS (x : PV T s) (k : Fin T.b) : coords hab (g x) k ∈ S :=
    Finset.mem_image.mpr ⟨(x,k), Finset.mem_univ _, rfl⟩
  have hScard : S.card ≤ (Fintype.card T.R + s*T.a)*T.b := calc
    S.card ≤ Fintype.card (PV T s × Fin T.b) := Finset.card_image_le.trans_eq (Finset.card_univ)
    _ = _ := by simp [PV]
  have hsubset (x : K) (hx : x ∈ U) : x ∈ Set.range c ∨ x ∈ S := by
    rcases hm x hx with h | ⟨r,hr,j,hj⟩
    · exact .inl h
    · right
      let i := enum ⟨r,hr⟩
      have hl : label i = r := congrArg Subtype.val (enum.symm_apply_apply ⟨r,hr⟩)
      have h := memS (.inr (i,u₀)) j
      change coords hab (v (.inr (label i,u₀))) j ∈ S at h
      change coords hab (v (.inr (r,u₀))) j = x at hj
      rwa [hl,hj] at h
  -- Reindex the s*b edges and apply the interpolation deficit.
  obtain ⟨q,out,heq,hq,ho⟩ := rows (T.power s) hab (specialize p c) g adj
  let idx : Fin m ≃ (T.power s).E := (Fintype.equivFinOfCardEq (by
    change Fintype.card (Fin s × T.E) = s * T.b
    rw [Fintype.card_prod, Fintype.card_fin])).symm
  have h := dimension_bound c (idx.toEmbedding.trans q) (out ∘ idx) (fun e ↦ heq (idx e)) S U
    (fun e j ↦ by obtain ⟨x,k,hx⟩ := hq (idx e) j; exact hx ▸ memS x k)
    (fun e i ↦ by obtain ⟨x,k,hx⟩ := ho (idx e) i; change out (idx e) i ∈ S; rw [← hx]; exact memS x k) hi hsubset
  rw [hU] at h
  have cancel : (Fintype.card T.R + s*T.a)*T.b = T.b * Fintype.card T.R + T.a*m := by
    dsimp only [m]; ring
  rw [cancel] at hScard
  have : T.b * Fintype.card T.R < s := Nat.lt_succ_self _
  omega

end TurEx
