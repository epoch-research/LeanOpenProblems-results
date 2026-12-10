import Submission.PathMatch
import Submission.PathFits
/-! The auxiliary shape is on exactly the vertices occurring in selected
branch pairs. Every auxiliary vertex (including an image of an isolated vertex
of the forbidden shape) has the prescribed actual hub adjacency. -/
namespace E571.Route
open Function Finset SimpleGraph E571.Route.Seq
noncomputable section
variable {W : Type} [Fintype W] {m : ℕ}

lemma make_shadow (G : SimpleGraph W) [DecidableRel G.Adj] (χ : W → Fin (m+4))
    (T : Finset (Full W m)) (hT : T.Nonempty) (hP : Layered G χ T) (z z' : W)
    (he : ∀ p ∈ T, endpoints p = (z,z'))
    (hpair : (T : Set (Full W m)).InjOn (branches (m := m)))
    (hmid : Injective (fun u : T × Fin m => inside u.1.val u.2)) :
    ∃ A : Shape, Routed A m G ∧ Fintype.card A.V ≤ G.degree z + G.degree z' ∧ T.card ≤ edges A.graph ∧
      ∀ v : A.V, ∃ e : A.E, A.src e = v ∨ A.dst e = v := by
  classical
  let L := T.image left
  let R := T.image right
  let U := L ∪ R
  have hcL (x) (hx : x ∈ L) : (χ x).val = 1 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx; exact hP.get_color hp (by omega)
  have hcR (x) (hx : x ∈ R) : (χ x).val = m+2 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx; exact hP.get_color hp (by omega)
  have hcU (v : U) : (χ v).val = 1 ∨ (χ v).val = m+2 := (mem_union.mp v.property).imp (hcL _) (hcR _)
  have hcM (p : T) (i : Fin m) : (χ (inside p.val i)).val = i.val+2 := hP.get_color p.property (by omega)
  have hconnL : L ⊆ G.neighborFinset z := by
    intro x hx; obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have h0 : get p 0 = z := congrArg Prod.fst (he p hp)
    simpa [left,← h0] using (hP p hp).1 0 (by omega)
  have hconnR : R ⊆ G.neighborFinset z' := by
    intro x hx; obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have h1 : get p (m+3) = z' := congrArg Prod.snd (he p hp)
    simpa [right,← h1] using ((hP p hp).1 (m+2) (by omega)).symm
  let side (v : U) := decide (v.val ∈ R)
  let src (p : T) : U := ⟨left p.val,mem_union_left _ (mem_image_of_mem _ p.property)⟩
  let dst (p : T) : U := ⟨right p.val,mem_union_right _ (mem_image_of_mem _ p.property)⟩
  let A : Shape := {
    V := U, E := T, fv := inferInstance, fe := inferInstance,
    side := side, src := src, dst := dst,
    src_side := by intro p; simp only [side,decide_eq_false_iff_not]; intro hh; have h1 := hcR _ hh; have h2 := hcL _ (mem_image_of_mem left p.property); change (χ (left p.val)).val = m+2 at h1; omega,
    dst_side := by intro p; exact decide_eq_true (mem_image_of_mem right p.property),
    pair_inj := by intro p q h; apply Subtype.ext; apply hpair p.property q.property; exact Prod.ext (congrArg (fun z : U × U => z.1.val) h) (congrArg (fun z : U × U => z.2.val) h) }
  obtain ⟨p₀,hp₀⟩ := hT
  have hz : (χ z).val = 0 := (congrArg (fun w => (χ w).val) (congrArg Prod.fst (he p₀ hp₀))).symm.trans (hP.get_color hp₀ (by omega))
  have hz' : (χ z').val = m+3 := (congrArg (fun w => (χ w).val) (congrArg Prod.snd (he p₀ hp₀))).symm.trans (hP.get_color hp₀ (by omega))
  let hub (b : Bool) := if b then z' else z
  have hzz : z ≠ z' := by intro h; rw [h] at hz; omega
  have hhubI : Injective hub := by rintro (_|_) (_|_) hh <;> first | rfl | exact (hzz hh).elim | exact (hzz hh.symm).elim
  let middle (p : T × Fin m) := inside p.1.val p.2
  have hAll : Injective (Sum.elim hub (Sum.elim (Subtype.val (p := (· ∈ U))) middle)) := by
    apply sum_inj hhubI (sum_inj Subtype.val_injective hmid _)
    · rintro b (v|⟨p,i⟩) hh <;> have h' := congrArg (fun w => (χ w).val) hh
      · have := hcU v; cases b <;> simp [hub] at h' <;> omega
      · have := hcM p i; cases b <;> simp [hub,middle] at h' <;> omega
    · intro v u hh; have := hcU v; have := hcM u.1 u.2; have heq := congrArg (fun w => (χ w).val) hh; change (χ v.val).val = (χ (inside u.1.val u.2)).val at heq; omega
  let f : SV A m ↪ W := ⟨_,hAll⟩
  have hrt : Routed A m G := by
    apply route_of_traces A m G f _ (fun p => cut 1 (m+1) p.val)
    · intro p; exact (hP p.val p.property).1.cut (by omega)
    · intro p; change endpoints (cut 1 (m+1) p.val) = (left p.val,right p.val); simp [endpoints,left,right,show 1+(m+1)=m+2 by omega]
    · intro p i; change get (cut 1 (m+1) p.val) (i.val+1) = inside p.val i
      rw [cut_get _ _ (by omega)]; congr 1; omega
    · intro v; change G.Adj (hub (side v)) v.val
      by_cases hv : v.val ∈ R
      · simpa [hub,side,hv] using hconnR hv
      · simpa [hub,side,hv] using hconnL ((mem_union.mp v.property).resolve_right hv)
  refine ⟨A,hrt,?_,?_,?_⟩
  · change Fintype.card U ≤ _; simp only [Fintype.card_coe]; exact (card_union_le ..).trans (by simpa only [card_neighborFinset_eq_degree] using Nat.add_le_add (card_le_card hconnL) (card_le_card hconnR))
  · simpa only [A,Fintype.card_coe] using shape_edges_ge A
  · intro v; rcases mem_union.mp v.property with h|h <;> obtain ⟨q,hq,heq⟩ := mem_image.mp h
    · exact ⟨⟨q,hq⟩,Or.inl (Subtype.ext heq)⟩
    · exact ⟨⟨q,hq⟩,Or.inr (Subtype.ext heq)⟩

/-- Uniform finite shadow inequality, before applying any real-exponent bound. -/
theorem shadow_bound (H : Shape) (m K : ℕ) : ∃ D J : ℕ,
    ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] (d : ℕ),
    D < d → (∀ w, d ≤ G.degree w ∧ G.degree w ≤ K*d) → ¬ Routed H m G →
    ∃ A : Shape, Routed A m G ∧ Fintype.card A.V ≤ 2*K*d ∧
      d^(m+3) ≤ J*Fintype.card W*edges A.graph := by
  classical
  obtain ⟨D,Z,A,h⟩ := cert_length H m K (m+1) le_rfl
  refine ⟨D,Z*privateC m A,?_⟩
  intro W _ _ G _ d hd hg hf
  obtain ⟨χ,P,hP,hcnt,hcap⟩ := h W G d hd hg hf
  obtain ⟨⟨z,z'⟩,_,hBcnt⟩ := max_fiber P univ endpoints (by simp) univ_nonempty
  let B := fiber P endpoints (z,z')
  have hB : B ⊆ P := fun _ hp => (mem_fiber.mp hp).1
  obtain ⟨T,hT,hTcnt,hpair,hmid⟩ := match_paths G χ P hP hB (fun _ hp => (mem_fiber.mp hp).2) A (fun a j ha hj => hcap a j hj ha)
  have hmain : d^(m+3) ≤ (Z*privateC m A)*Fintype.card W*T.card := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := W))
    calc Fintype.card W*d^(m+3) ≤ Z*P.card := hcnt
         _ ≤ Z*((Fintype.card W*Fintype.card W)*B.card) := Nat.mul_le_mul_left _ (by simpa [B] using hBcnt)
         _ ≤ Z*((Fintype.card W*Fintype.card W)*(privateC m A*T.card)) := by gcongr
         _ = _ := by ring
  have hpos : T.Nonempty := card_pos.mp (by by_contra! hh; rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hmain; have := pow_pos (show 0 < d by omega) (m+3); omega)
  obtain ⟨S,hrt,hsize,hE,_⟩ := make_shadow G χ T hpos (fun p hp => hP p (hB (hT hp))) z z' (fun p hp => (mem_fiber.mp (hT hp)).2) hpair hmid
  exact ⟨S,hrt,hsize.trans ((Nat.add_le_add (hg z).2 (hg z').2).trans_eq (by ring)),hmain.trans (Nat.mul_le_mul_left _ hE)⟩
end
end E571.Route
