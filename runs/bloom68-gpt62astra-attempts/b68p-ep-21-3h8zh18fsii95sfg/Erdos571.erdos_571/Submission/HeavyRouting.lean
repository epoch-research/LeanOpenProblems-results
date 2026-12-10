import Submission.HeavyWord
/-! Greedy simultaneous realization of a protected complete bipartite relation. -/
namespace TurEx.Hvy
open Finset SimpleGraph Function
open scoped Classical

/-- Greedily allocate one injective block per index, keeping all blocks disjoint. -/
private theorem blocks {I J W : Type} [Fintype I] [Fintype J] [Nonempty W]
    (good : I → (J → W) → Prop)
    (avail : ∀ i (Z : Finset W), Z.card ≤ Fintype.card I * Fintype.card J →
      ∃ g, good i g ∧ Injective g ∧ ∀ a, g a ∉ Z) :
    ∃ f : I × J ↪ W, ∀ i, good i (fun a ↦ f (i,a)) := by
  classical
  have aux (S : Finset I) : ∃ f : I → J → W, (∀ i ∈ S, good i (f i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, ∀ a b, f i a = f j b → i = j ∧ a = b := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ _ ↦ Classical.arbitrary _,by simp,by simp⟩
    | insert i S hi ih =>
      obtain ⟨f,hf,hinj⟩ := ih
      let Z := (S ×ˢ (univ : Finset J)).image (Function.uncurry f)
      have hZ : Z.card ≤ Fintype.card I * Fintype.card J := by
        apply card_image_le.trans; rw [card_product,card_univ]; gcongr; exact card_le_univ S
      obtain ⟨g,hg,ginj,hfresh⟩ := avail i Z hZ
      have hdis {j} (hj : j ∈ S) (a b) : g a ≠ f j b := by
        intro he; apply hfresh a
        exact he ▸ mem_image.mpr ⟨(j,b), mem_product.mpr ⟨hj,mem_univ _⟩,rfl⟩
      refine ⟨fun j ↦ if j = i then g else f j,?_,?_⟩
      · intro j hj; by_cases h : j = i
        · simpa [h] using hg
        · simpa [h] using hf j ((mem_insert.mp hj).resolve_left h)
      · intro j hj k hk a b he
        by_cases h₁ : j = i <;> by_cases h₂ : k = i <;> simp only [h₁,h₂,if_true,if_false] at he
        · exact ⟨h₁.trans h₂.symm,ginj he⟩
        · exact (hdis ((mem_insert.mp hk).resolve_left h₂) _ _ he).elim
        · exact (hdis ((mem_insert.mp hj).resolve_left h₁) _ _ he.symm).elim
        · exact hinj j ((mem_insert.mp hj).resolve_left h₁) k ((mem_insert.mp hk).resolve_left h₂) _ _ he
  obtain ⟨f,hf,hinj⟩ := aux univ
  refine ⟨⟨uncurry f,?_⟩,fun i ↦ hf i (mem_univ _)⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  exact Prod.ext (hinj i (mem_univ _) j (mem_univ _) a b h).1 (hinj i (mem_univ _) j (mem_univ _) a b h).2

variable {W : Type} {G : SimpleGraph W}

private theorem private_path {x y : W} {h m : ℕ} (hp : Protected G (h+1) m x y)
    (Z : Finset W) (hZ : Z.card ≤ m) : ∃ f : Fin h → W, Injective f ∧ (∀ a, f a ∉ Z) ∧
      ∀ i : Fin (h+1), G.Adj (stretch x y f i.castSucc) (stretch x y f i.succ) := by
  classical
  let Z' := (Z.erase x).erase y
  have hcard : Z'.card ≤ m := (card_le_card (erase_subset _ _)).trans ((card_le_card (erase_subset _ _)).trans hZ)
  obtain ⟨p,hok,he,hcl⟩ := hp Z' hcard (by simp [Z']) (by simp [Z'])
  have ⟨h₁,h₂⟩ : beg p = x ∧ tip p = y := Prod.mk.inj he
  let f (a : Fin h) := p a.castSucc.succ
  refine ⟨f,(hok.1.comp (Fin.succ_injective _)).comp (Fin.castSucc_injective _),?_,?_⟩
  · intro a ha; apply hcl a.castSucc.succ
    have he₁ : f a ≠ x := by
      rw [← h₁]; apply hok.1.ne; intro he; have := congrArg Fin.val he; simp at this
    have he₂ : f a ≠ y := by
      rw [← h₂]; apply hok.1.ne; intro he; have := congrArg Fin.val he; simp at this; omega
    exact mem_erase.mpr ⟨he₂,mem_erase.mpr ⟨he₁,ha⟩⟩
  · have heq : stretch x y f = p := by
      funext i
      refine Fin.cases (by simpa [stretch] using h₁.symm) (fun j ↦ ?_) i
      refine Fin.lastCases (by simpa [stretch] using h₂.symm) (fun a ↦ by simp [stretch,f]) j
    simpa only [heq] using hok.2

abbrev budget (P : Pat) (h : ℕ) := Fintype.card P.E*h + Fintype.card P.V + 2
abbrev need (P : Pat) := Fintype.card P.V + 3

/-- The banks need not be disjoint: assign distinct branch vertices first, then
use the protection budget to allocate all private interiors. -/
theorem realize [Nonempty W] (P : Pat) (h : ℕ) {z w : W} (hzw : z ≠ w) (X Y : Finset W)
    (hX : need P ≤ X.card) (hY : need P ≤ Y.card)
    (hx : ∀ x ∈ X, G.Adj z x) (hy : ∀ y ∈ Y, G.Adj w y)
    (hrel : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y → Protected G (h+1) (budget P h) x y) :
    Nonempty (Routing P h G) := by
  classical
  let bank (v : P.V) := if P.side v then Y else X
  let good (v : P.V) (f : Unit → W) := f () ∈ bank v ∧ f () ≠ z ∧ f () ≠ w
  have avail (v : P.V) (Z : Finset W) (hZ : Z.card ≤ Fintype.card P.V * Fintype.card Unit) :
      ∃ g, good v g ∧ Injective g ∧ ∀ a, g a ∉ Z := by
    have hv : need P ≤ (bank v).card := by dsimp [bank]; split <;> assumption
    have hh : (insert z (insert w Z)).card < (bank v).card := by
      have := card_insert_le z (insert w Z); have := card_insert_le w Z; simp at hZ; dsimp [need] at hv; omega
    obtain ⟨a,ha,ha'⟩ := exists_mem_notMem_of_card_lt_card hh
    simp only [mem_insert,not_or] at ha'
    exact ⟨fun _ ↦ a,⟨ha,ha'.1,ha'.2.1⟩,fun _ _ _ ↦ Subsingleton.elim ..,fun _ ↦ ha'.2.2⟩
  obtain ⟨fv,hv⟩ := blocks good avail
  let f (v : P.V) := fv (v,())
  have hf : Injective f := fun _ _ h ↦ congrArg Prod.fst (fv.injective h)
  have hbank (v) : f v ∈ bank v := (hv v).1
  let base := insert z (insert w (univ.image f))
  have hbase : base.card ≤ Fintype.card P.V+2 := by
    have h₁ := card_insert_le z (insert w (univ.image f)); have h₂ := card_insert_le w (univ.image f)
    have h₃ := card_image_le (s := univ) (f := f); rw [card_univ] at h₃; dsimp only [base]; omega
  let goodE (e : P.E) (g : Fin h → W) := (∀ a, g a ∉ base) ∧
    ∀ i : Fin (h+1), let p := stretch (f (P.left e)) (f (P.right e)) g; G.Adj (p i.castSucc) (p i.succ)
  have availE (e : P.E) (Z : Finset W) (hZ : Z.card ≤ Fintype.card P.E * Fintype.card (Fin h)) :
      ∃ g, goodE e g ∧ Injective g ∧ ∀ a, g a ∉ Z := by
    have hp := hrel (f (P.left e)) (by simpa [bank,P.sl] using hbank (P.left e))
      (f (P.right e)) (by simpa [bank,P.sr] using hbank (P.right e)) (hf.ne (by
        intro he; have := congrArg P.side he; simp [P.sl,P.sr] at this))
    have hsize : (Z ∪ base).card ≤ budget P h := by
      have := card_union_le Z base; simp at hZ; dsimp [budget]; omega
    obtain ⟨g,gi,hg,hpath⟩ := private_path hp (Z ∪ base) hsize
    exact ⟨g,⟨fun a hm ↦ hg a (mem_union_right _ hm),hpath⟩,gi,fun a hm ↦ hg a (mem_union_left _ hm)⟩
  obtain ⟨g,hg⟩ := blocks goodE availE
  let hub (s : Bool) := if s then w else z
  have hinj : Injective hub := by intro a b; cases a <;> cases b <;> simp [hub,hzw,hzw.symm]
  have intdis (p : P.E × Fin h) : g p ∉ base := (hg p.1).1 p.2
  refine ⟨⟨⟨Sum.elim hub (Sum.elim f g),hinj.sumElim (hf.sumElim g.injective ?_) ?_⟩,?_,?_⟩⟩
  · intro v p he; apply intdis p; rw [← he]; simp [base]
  · intro b a; cases a with
    | inl v => cases b; exact (hv v).2.1.symm; exact (hv v).2.2.symm
    | inr p => intro he; apply intdis p; change hub b = g p at he; rw [← he]; cases b <;> simp [base,hub]
  · intro v; change G.Adj (hub (P.side v)) (f v)
    cases he : P.side v with
    | false => exact hx _ (by simpa [bank,he] using hbank v)
    | true => exact hy _ (by simpa [bank,he] using hbank v)
  · intro e i; exact (hg e).2 i

end TurEx.Hvy
