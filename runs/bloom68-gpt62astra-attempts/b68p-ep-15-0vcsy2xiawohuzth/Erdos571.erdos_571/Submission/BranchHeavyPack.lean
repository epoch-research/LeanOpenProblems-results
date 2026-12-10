import Submission.BranchHeavyLayout

/-! # Packing private jumps with an already embedded frame -/

noncomputable section
namespace Erdos571.Branch.HeavyAux

open Finset

variable {I X Y V : Type}

def merge (f : X ↪ V) (g : Y ↪ V) (hne : ∀ x y, f x ≠ g y) : X ⊕ Y ↪ V :=
  ⟨Sum.elim f g, f.injective.sumElim g.injective hne⟩

/-- The image of a finite embedding, used to reserve its vertices. -/
def used [Fintype X] (f : X ↪ V) : Finset V := univ.map f

@[simp] lemma card_used [Fintype X] (f : X ↪ V) : (used f).card = Fintype.card X := by
  simp [used]

lemma mem_used [Fintype X] (f : X ↪ V) (x : X) : f x ∈ used f := mem_map_of_mem _ (mem_univ _)

/-- Greedily pack one row for each index. The specification of the row is
allowed to depend on the index (the two ends of its jump will be fixed). -/
private theorem packFin [Fintype X] (n : ℕ) (P : Fin n → (X → V) → Prop)
    (fresh : ∀ i (W : Finset V), W.card ≤ n * Fintype.card X →
      ∃ f : X ↪ V, (∀ x, f x ∉ W) ∧ P i f) :
    ∃ f : Fin n × X ↪ V, ∀ i, P i (fun x => f (i,x)) := by
  induction n with
  | zero => exact ⟨⟨fun t => t.1.elim0, fun {t} => t.1.elim0⟩, fun i => i.elim0⟩
  | succ n ih =>
    have hc := Nat.mul_le_mul_right (Fintype.card X) (Nat.le_succ n)
    obtain ⟨old, hold⟩ := ih (fun i => P i.succ) (fun i W hw => fresh i.succ W (hw.trans hc))
    obtain ⟨g, hg, hP⟩ := fresh 0 (used old) (by simpa using hc)
    let row : Fin (n+1) → X → V := Fin.cons (g : X → V) (fun i x => old (i,x))
    have hn (x : X) (t : Fin n × X) : g x ≠ old t := fun he => hg x (he ▸ mem_used old t)
    have inj : Function.Injective (fun t : Fin (n+1) × X => row t.1 t.2) := by
      rintro ⟨i,x⟩ ⟨j,y⟩
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun he => Prod.ext rfl (g.injective he)
      · exact fun he => (hn _ _ he).elim
      · exact fun he => (hn _ _ he.symm).elim
      · exact fun he => congrArg (Prod.map Fin.succ id) (old.injective he)
    exact ⟨⟨_, inj⟩, Fin.cases hP hold⟩

private theorem packRows [Fintype I] [Fintype X] (P : I → (X → V) → Prop)
    (fresh : ∀ i (W : Finset V), W.card ≤ Fintype.card I * Fintype.card X →
      ∃ f : X ↪ V, (∀ x, f x ∉ W) ∧ P i f) :
    ∃ f : I × X ↪ V, ∀ i, P i (fun x => f (i,x)) := by
  let u := Fintype.equivFin I
  obtain ⟨g,hg⟩ := packFin _ (fun i => P (u.symm i)) (fun i => fresh (u.symm i))
  refine ⟨(u.toEmbedding.prodMap (Function.Embedding.refl X)).trans g, fun i => ?_⟩
  change P i (fun x => g (u i,x))
  simpa only [Equiv.symm_apply_apply] using hg (u i)

variable [Fintype V] {G : SimpleGraph V} {j M b : ℕ}

private theorem freshWord {x y : V} (rich : Rich G j M x y ∨ Rich G j M y x)
    (Z : Finset V) (hZ : Z.card ≤ M) :
    ∃ w : Word V j, IsPath G w ∧ w 0 = x ∧ w (Fin.last j) = y ∧
      ∀ i : Fin (j+1), i.val ≠ 0 → i.val ≠ j → w i ∉ Z := by
  rcases rich with hr | hr
  · exact hr.2 Z hZ
  · obtain ⟨w,hw,hy,hx,hoff⟩ := hr.2 Z hZ
    refine ⟨fun i => w i.rev, ⟨hw.1.comp Fin.rev_injective, fun i => ?_⟩, ?_, ?_, ?_⟩
    · simpa [Fin.rev_castSucc, Fin.rev_succ] using (hw.2 i.rev).symm
    · simpa using hx
    · simpa using hy
    · intro i hi hi'
      have := i.isLt
      exact hoff _ (by rw [Fin.val_rev]; omega) (by rw [Fin.val_rev]; omega)

private theorem freshSegment {x y : V} (rich : Rich G (b+1) M x y ∨ Rich G (b+1) M y x)
    (Z : Finset V) (hZ : Z.card ≤ M) :
    ∃ f : Fin b ↪ V, (∀ z, f z ∉ Z) ∧ ∀ i : Fin (b+1),
      G.Adj (segment x f y i.castSucc) (segment x f y i.succ) := by
  obtain ⟨w, hw, hx, hy, hoff⟩ := freshWord rich Z hZ
  let f : Fin b ↪ V := ⟨fun z => w z.castSucc.succ,
    hw.1.comp ((Fin.succ_injective _).comp (Fin.castSucc_injective _))⟩
  have he : segment x f y = w := by
    funext i
    cases i using Fin.cases with
    | zero => exact (segment_zero ..).trans hx.symm
    | succ i =>
      cases i using Fin.lastCases with
      | last => exact (segment_last ..).trans hy.symm
      | cast z => exact segment_inside ..
  refine ⟨f, fun z => hoff z.castSucc.succ (by simp) (by simpa using z.isLt.ne), ?_⟩
  rw [he]
  exact hw.2

variable {P Q E : Type} [Fintype P] [Fintype Q] [Fintype E] {a w h : ℕ}

/-- Reserve the entire frame on every call to `Rich`, as well as the rows
already packed. No step has to anticipate where a later joint might land. -/
theorem anchoredOfFrame (l : E → P) (r : E → Q) (len : (a+1)*(b+1)+w = h+1)
    (F : Frame P Q E a w ↪ V)
    (hL : ∀ p, G.Adj (F (lk none)) (F (lk (some p))))
    (hR : ∀ q, G.Adj (F (rk none)) (F (rk (some (.inl q)))))
    (ht : ∀ e (z : Fin w), G.Adj (F (rk (fanPt r e z.castSucc))) (F (rk (fanPt r e z.succ))))
    (cap : Fintype.card (Frame P Q E a w) + Fintype.card (Jump E a)*b ≤ M)
    (rich : ∀ e (t : Fin (a+1)), let x := F (joints l r e t.castSucc); let y := F (joints l r e t.succ)
      Rich G (b+1) M x y ∨ Rich G (b+1) M y x) : Anchored G l r h := by
  classical
  let x (i : Jump E a) := F (joints l r i.1 i.2.castSucc)
  let y (i : Jump E a) := F (joints l r i.1 i.2.succ)
  let spec (i : Jump E a) (g : Fin b → V) := (∀ z, g z ∉ used F) ∧
    ∀ z : Fin (b+1), G.Adj (segment (x i) g (y i) z.castSucc) (segment (x i) g (y i) z.succ)
  have fresh (i : Jump E a) (W : Finset V) (hw : W.card ≤ Fintype.card (Jump E a)*Fintype.card (Fin b)) :
      ∃ f : Fin b ↪ V, (∀ z, f z ∉ W) ∧ spec i f := by
    have hZ : (used F ∪ W).card ≤ M := calc
      _ ≤ (used F).card + W.card := card_union_le ..
      _ ≤ _ := by simp only [Fintype.card_fin] at hw; rw [card_used]; omega
    obtain ⟨f,hoff,hf⟩ := freshSegment (rich i.1 i.2) _ hZ
    exact ⟨f, fun z => (notMem_union.mp (hoff z)).2, fun z => (notMem_union.mp (hoff z)).1, hf⟩
  obtain ⟨rows,hrows⟩ := packRows spec fresh
  let Φ := merge F rows (fun u ⟨i,k⟩ he => (hrows i).1 k (show rows (i,k) ∈ used F by rw [← he]; exact mem_used F u))
  apply anchoredOfFull l r len Φ hL hR ht
  intro e t z
  have hh (i : Fin (b+2)) : Φ (jumpWord l r e t i) = segment (x (e,t)) (fun k => rows ((e,t),k)) (y (e,t)) i := by
    cases i using Fin.cases with
    | zero => simp [jumpWord]; rfl
    | succ i =>
      cases i using Fin.lastCases with
      | last => change Φ (jumpWord l r e t (Fin.last (b+1))) = segment _ _ _ (Fin.last (b+1)); simp [jumpWord]; rfl
      | cast k => simp [jumpWord]; rfl
  rw [hh, hh]
  exact (hrows (e,t)).2 z

end Erdos571.Branch.HeavyAux
