import Submission.Tangent.Coords
import Submission.Tangent.Instance
/-! Finite double-list obstruction in complex coordinates. -/
namespace HN508.Tangent
open Function
noncomputable section

def spoke (i : ℕ) := zCo (T i)
def site (w : ℕ) := zCo (W w)
lemma norm_spoke (i : ℕ) (h : i<18) : ‖spoke i‖=1 := norm_zCo_eq_one (T_unit i h)
private lemma cnorm {p q : Coord} (h : unitCo (subCo p q)) : ‖zCo p -zCo q‖=1 := by simpa [zCo_sub] using norm_zCo_eq_one h
private lemma norm01 : ‖spoke 0 - spoke 1‖=1 := cnorm (by decide +kernel)

/-- No five-coloring of this unit graph can simultaneously respect these spoke lists. -/
theorem no_spoke_lists (c : ℕ → Fin 5) (P : ℕ → Fin 5 → Prop)
    (sz : ∀ i<18, ∀ d : Fin 5, ∃ b : Fin 5, b≠d ∧ P i b)
    (ad : ∀ i<18, ∀ j<18, ‖spoke i-spoke j‖=1 → ∀ d, ¬(P i d ∧ P j d))
    (df : ∀ w<46, ∀ z<46, ‖site w-site z‖=1 → c w≠c z)
    (bn : ∀ i<18, ∀ w<46, ‖site w-spoke i‖=1 → site w-spoke i≠spoke i → site w-spoke i≠-spoke i → ¬P i (c w)) : False := by
 classical
 obtain ⟨a,_,ha⟩ := sz 0 (by decide) 0
 obtain ⟨b,hba,hb⟩ := sz 0 (by decide) a
 obtain ⟨d,_,hd⟩ := sz 1 (by decide) 0
 obtain ⟨e,hed,he⟩ := sz 1 (by decide) d
 have hdis := ad 0 (by decide) 1 (by decide) norm01
 let f : Fin 4 → Fin 5 := ![a,b,d,e]
 have hi : Injective f := by
   intro i j hh
   fin_cases i <;> fin_cases j <;> simp_all [f,Function.Injective] <;> grind
 obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun i : Fin 4 => i.castSucc) f (Fin.castSucc_injective _) hi
 let newP (i k : ℕ) := P i (σ ⟨k%5,Nat.mod_lt _ (by decide)⟩)
 apply notModel
 refine {col := fun w => σ.symm (c w), pal := newP, size := ?_, adj := ?_, diff := ?_, ban := ?_, sym := ?_}
 · intro i hi k hk
   obtain ⟨j,hj,hP⟩ := sz i hi (σ ⟨k,hk⟩)
   let b := σ.symm j
   refine ⟨b.val,b.isLt,?_,?_⟩
   · intro heq; apply hj; apply σ.symm.injective; exact Fin.ext (by simpa [b] using heq)
   · simpa [b, newP,Nat.mod_eq_of_lt] using hP
 · intro i hi j hj _ hk ht
   exact ad i hi j hj (cnorm ht) _
 · intro w hw z hz ht h; exact df w hw z hz (cnorm ht) (σ.symm.injective h)
 · intro i hi w hw ht h1 h2 hP
   have h1' : site w-spoke i ≠ spoke i := by intro he; exact h1 (zCo_injective (by simpa [zCo_sub,spoke,site] using he))
   have h2' : site w-spoke i ≠ -spoke i := by intro he; exact h2 (zCo_injective (by simpa [zCo_sub,zCo_neg,site,spoke] using he))
   apply bn i hi w hw (cnorm ht) h1' h2'
   simpa [newP,Nat.mod_eq_of_lt] using hP
 · have h0 : σ 0=a := hσ 0
   have h1 : σ 1=b := hσ 1
   have h2 : σ 2=d := hσ 2
   have h3 : σ 3=e := hσ 3
   exact ⟨(h0.symm ▸ ha : P 0 (σ 0)),(h1.symm ▸ hb : P 0 (σ 1)),(h2.symm ▸ hd : P 1 (σ 2)),(h3.symm ▸ he : P 1 (σ 3))⟩
end
end HN508.Tangent
