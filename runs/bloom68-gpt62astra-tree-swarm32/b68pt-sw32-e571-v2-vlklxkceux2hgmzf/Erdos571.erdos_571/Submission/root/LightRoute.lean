import Submission.LightSelected
import Submission.AnchoredRoutes

/-! Lifting a copy in the bipartite branch shadow to clean anchored routes. -/

open SimpleGraph

namespace Erdos571.Light

private def pathPos {k : ℕ} (i : Fin (k+1)) : Fin (k+3) := ⟨i.val+1, by omega⟩

private def routeIn {k : ℕ} (i : Fin (k-1)) : Fin (k+1) := ⟨i.val+1, by omega⟩

private theorem trim_rev_interior {k : ℕ} (i : Fin (k-1)) : (routeIn i).rev = routeIn i.rev := by
  apply Fin.ext
  simp only [routeIn, Fin.val_rev]
  omega

namespace Selected

variable {X V E : Type*} {G : SimpleGraph X} {k : ℕ} (S : Selected G k)

private def anchorVal (flip : Bool) (b : Bool) := if b ^^ flip then S.w else S.z

private theorem anchorCol (hne : S.P.Nonempty) (flip b : Bool) :
    S.χ (anchorVal S flip b) = if b ^^ flip then lastPos k else firstPos k := by
  obtain ⟨p,hp⟩ := hne
  have zc : S.χ S.z = firstPos k := by rw [← S.ends₀ p hp]; exact S.proper p hp _
  have wc : S.χ S.w = lastPos k := by rw [← S.ends₁ p hp]; exact S.proper p hp _
  simp only [anchorVal]
  split <;> assumption

private theorem ancInj (hne : S.P.Nonempty) (flip : Bool) : Function.Injective (anchorVal S flip) := by
  intro a b h
  have hc := congrArg S.χ h
  simp only [anchorCol S hne] at hc
  cases a <;> cases b <;> cases flip <;> try rfl
  all_goals
    have hv := congrArg Fin.val hc
    simp [firstPos,lastPos] at hv

private theorem anc_ne_br (hne : S.P.Nonempty) (flip a : Bool) (x : Subtype S.A ⊕ Subtype S.B) :
    anchorVal S flip a ≠ S.readBranch x := by
  intro h
  have hc := congrArg S.χ h
  rw [anchorCol S hne, S.branch_color] at hc
  split at hc <;> split at hc <;> have hv := congrArg Fin.val hc <;>
    simp [firstPos,lastPos,leftPos,rightPos] at hv

private theorem br_ne_in (x : Subtype S.A ⊕ Subtype S.B) (p : S.P) (i : Fin (k-1)) :
    S.readBranch x ≠ p.val (innerPos k i) := by
  intro h
  have hc := congrArg S.χ h
  rw [S.branch_color, S.proper _ p.prop] at hc
  split at hc
  · have hv := congrArg Fin.val hc; change k+1 = i.val+2 at hv; omega
  · have hv := congrArg Fin.val hc; change 1 = i.val+2 at hv; omega

private theorem anc_ne_in (hne : S.P.Nonempty) (flip a : Bool) (p : S.P) (i : Fin (k-1)) :
    anchorVal S flip a ≠ p.val (innerPos k i) := by
  intro h
  have hc := congrArg S.χ h
  rw [anchorCol S hne, S.proper _ p.prop] at hc
  split at hc <;> have hv := congrArg Fin.val hc <;> dsimp [firstPos,lastPos,innerPos] at hv <;> omega

/-- The unchanged or reversed route inside a selected `(k+2)`-path. -/
private def trim (p : S.P) (flip : Bool) (i : Fin (k+1)) :=
  p.val (pathPos (if flip then i.rev else i))

private theorem trim_walk (p : S.P) (flip : Bool) (i : Fin k) :
    G.Adj (trim S p flip i.castSucc) (trim S p flip i.succ) := by
  cases flip
  · exact S.walk _ p.prop (⟨i.val+1,by omega⟩ : Fin (k+2))
  · simp only [trim, if_true, Fin.rev_succ, Fin.rev_castSucc]
    exact (S.walk _ p.prop (⟨i.rev.val+1,by omega⟩ : Fin (k+2))).symm

private theorem trim_interior (p : S.P) (flip : Bool) (i : Fin (k-1)) :
    trim S p flip (routeIn i) = p.val (innerPos k (if flip then i.rev else i)) := by
  cases flip
  · rfl
  · simp only [trim, if_true, trim_rev_interior]; rfl

private theorem trimmedInj {pick : E → S.P} (hp : Function.Injective pick) (flip : Bool) :
    Function.Injective (fun ei : E × Fin (k-1) => trim S (pick ei.1) flip (routeIn ei.2)) := by
  rintro ⟨e,i⟩ ⟨d,j⟩ h
  dsimp only at h
  simp only [trim_interior] at h
  have hpq := S.privateInterior (pick e).val (pick e).prop (pick d).val (pick d).prop _ _ h
  have ho := congrArg S.χ h
  rw [S.proper _ (pick e).prop, S.proper _ (pick d).prop] at ho
  have hv := congrArg Fin.val ho
  refine Prod.ext (hp (Subtype.ext hpq)) ?_
  cases flip
  · apply Fin.ext
    change i.val + 2 = j.val + 2 at hv
    dsimp; omega
  · apply Fin.rev_injective
    apply Fin.ext
    change i.rev.val + 2 = j.rev.val + 2 at hv
    dsimp only; omega

/-- For every edge of a copy in an aligned shadow, pick its path in the matching orientation. -/
private theorem witnessPath {F : SimpleGraph V} (φ : F.Copy (crossGraph S.edgePairs))
    (src dst : E → V) (c : V → Bool) (hsrc : ∀ e, c (src e) = false)
    (hadj : ∀ e, F.Adj (src e) (dst e)) (flip : Bool)
    (halign : ∀ v, (φ v).isRight = (c v ^^ flip)) (e : E) :
    ∃ p : S.P, trim S p flip 0 = S.readBranch (φ (src e)) ∧
      trim S p flip (Fin.last k) = S.readBranch (φ (dst e)) := by
  have hs := halign (src e)
  rw [hsrc] at hs
  have hh := φ.toHom.map_adj (hadj e)
  change (crossGraph S.edgePairs).Adj (φ (src e)) (φ (dst e)) at hh
  obtain ⟨p,hp₁,hp₂⟩ := S.pathFor hh
  rw [hs] at hp₁ hp₂
  cases flip
  · exact ⟨p,hp₁,hp₂⟩
  · refine ⟨p,?_,?_⟩
    · simp only [trim, if_true, Fin.rev_zero]; exact hp₂
    · simp only [trim, if_true, Fin.rev_last]; exact hp₁

/-- A separated path family in the light case and an aligned copy in its branch shadow
provide the data `AnchoredRoutes` needed to embed the forbidding stretched power. -/
noncomputable def anchoredRoutes {F : SimpleGraph V} (S : Selected G k)
    (hne : S.P.Nonempty) (hk : 0 < k) (φ : F.Copy (crossGraph S.edgePairs))
    (src dst : E → V) (c : V → Bool) (hsrc : ∀ e, c (src e) = false)
    (hadj : ∀ e, F.Adj (src e) (dst e)) (e_sep : Function.Injective (fun e => (src e,dst e)))
    (flip : Bool) (halign : ∀ v, (φ v).isRight = (c v ^^ flip)) :
    AnchoredRoutes G src dst c k := by
  classical
  choose pick h₁ h₂ using witnessPath S φ src dst c hsrc hadj flip halign
  let br : V → X := fun v => S.readBranch (φ v)
  have hbr : Function.Injective br := (S.readBranch_injective hk).comp φ.injective
  have hp : Function.Injective pick := by
    intro e d h
    apply e_sep
    exact Prod.ext (hbr (by simp only [← h₁,br,h])) (hbr (by simp only [← h₂,br,h]))
  refine { anchor := anchorVal S flip, branch := br, route := fun e => trim S (pick e) flip
           start := h₁, finish := h₂, walk := fun e i => trim_walk S (pick e) flip i
           attach := ?_, inj := ?_ }
  · intro v; simpa only [anchorVal, br, ← halign v] using S.branch_adj (φ v)
  · refine Sum.elim_injective.mpr ⟨ancInj S hne flip, Sum.elim_injective.mpr ⟨hbr,trimmedInj S hp flip,?_⟩,?_⟩
    · rintro v ⟨e,i⟩
      change S.readBranch (φ v) ≠ trim S (pick e) flip (routeIn i)
      simpa only [trim_interior] using br_ne_in S (φ v) (pick e) (if flip then i.rev else i)
    · rintro a (v|⟨e,i⟩)
      · exact anc_ne_br S hne flip a (φ v)
      · change anchorVal S flip a ≠ trim S (pick e) flip (routeIn i)
        simpa only [trim_interior] using anc_ne_in S hne flip a (pick e) (if flip then i.rev else i)

end Selected
end Erdos571.Light
