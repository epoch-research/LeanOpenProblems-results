import Submission.Fans

/-! A level and a fan at that level with matching colors of ordered pairs. -/
namespace E595
noncomputable section

structure Name where
  val : Set ℕ

instance : LinearOrder Name := (exists_wellFoundedLT Name).choose
instance : WellFoundedLT Name := (exists_wellFoundedLT Name).choose_spec
instance : Inhabited Name := ⟨⟨∅⟩⟩

/-- Two names have the same natural label. Sorting them only fixes orientation. -/
theorem repeat_color (c : Name → ℕ) : ∃ a b : Name, a < b ∧ c a = c b := by
  classical
  have hn : ¬ Function.Injective c := by
    intro hi
    let f : ℕ → Set ℕ := fun n => (Function.invFun c n).val
    apply Function.cantor_surjective f
    intro s
    exact ⟨c ⟨s⟩,congrArg Name.val (Function.leftInverse_invFun hi ⟨s⟩)⟩
  obtain ⟨a,b,hc,hab⟩ := Function.not_injective_iff.mp hn
  rcases lt_or_gt_of_ne hab with h|h
  · exact ⟨a,b,h,hc⟩
  · exact ⟨b,a,h,hc.symm⟩

abbrev Target := Fin 3 ×ₗ Name
abbrev D := Three Target (Set ℕ)
abbrev Matrix := D → D → Set ℕ
abbrev Width := One Target Matrix
abbrev Inner := Paths D Width Matrix
abbrev State := D × Inner

/-- All targets lie later. The paths of any two targets at increasing levels
first differ at the level of the source. -/
def Licensed (u : State) (S : Set State) : Prop :=
  (∀ v ∈ S, u.1 < v.1) ∧ ∀ v ∈ S, ∀ w ∈ S, v.1 < w.1 → Split u.1 v.2 w.2

private def h₀ : Target := toLex (0,default)
private def h₁ : Target := toLex (1,default)
private def tail (a : Name) : Target := toLex (2,a)

/-- This concerns an arbitrary labeling even of pairs that will not be
used. In the application its value is a *set* of possible spoke colors. -/
theorem focus (F : State → State → Set ℕ) :
    ∃ (u : State) (v : Name → State),
      Licensed u (Set.range v) ∧ StrictMono (fun a => (v a).1) ∧
      ∀ a b, a < b → F u (v a) = F (v a) (v b) := by
  let c (x y : Inner) : Matrix := fun d e => F (d,x) (e,y)
  obtain ⟨x,m,H⟩ := path_array c
  -- Thin within each splitting row for its full matrix-valued outgoing color.
  choose g M hg hM using fun (d : D) => homogeneous_one (I := Target)
    (fun l : Width => m (toLex (d,l)))
  -- The first argument selects a splitting row, the other two an entry
  -- of its matrix. One triple partition makes both required entries agree.
  obtain ⟨f,R,hf,hR⟩ := homogeneous_three (I := Target) (fun h d e => M h d e)
  have h01 : h₀ < h₁ := Prod.Lex.left _ _ (by decide : (0 : Fin 3) < 1)
  have h1t (a : Name) : h₁ < tail a := Prod.Lex.left _ _ (by decide : (1 : Fin 3) < 2)
  have htail : StrictMono tail := fun _ _ h => Prod.Lex.right _ h
  let s : D ×ₗ Width := toLex (f h₀, g (f h₀) h₀)
  let t (a : Name) : D ×ₗ Width := toLex (f h₁, g (f h₁) (tail a))
  let u : State := (f h₁, x s)
  let v (a : Name) : State := (f (tail a), x (t a))
  have hst (a : Name) : s < t a := Prod.Lex.left _ _ (hf h01)
  have htt {a b : Name} (h : a < b) : t a < t b := Prod.Lex.right _ (hg _ (htail h))
  have hm : StrictMono (fun a => (v a).1) := hf.comp htail
  refine ⟨u,v,⟨?_,?_⟩,hm,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact hf (h1t a)
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hab
    exact (H (t a) (t b) (htt (hm.lt_iff_lt.mp hab))).1
  · intro a b hab
    have H₀ := (H s (t a) (hst a)).2.trans (hM (f h₀) h₀)
    have H₁ := (H (t a) (t b) (htt hab)).2.trans (hM (f h₁) (tail a))
    calc
      F u (v a) = M (f h₀) (f h₁) (f (tail a)) := congrFun (congrFun H₀ _) _
      _ = R := hR _ _ _ h01 (h1t a)
      _ = M (f h₁) (f (tail a)) (f (tail b)) := (hR _ _ _ (h1t a) (htail hab)).symm
      _ = F (v a) (v b) := (congrFun (congrFun H₁ _) _).symm

end
end E595
