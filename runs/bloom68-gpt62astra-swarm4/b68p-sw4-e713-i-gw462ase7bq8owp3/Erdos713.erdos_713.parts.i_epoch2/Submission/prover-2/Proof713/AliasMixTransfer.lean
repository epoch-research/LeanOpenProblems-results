import Submission.Proof713.AliasMixMacro
import Submission.Proof713.AliasMixCounts

/-! Transfer any negligible set of uniform triples to non-star point triples in
the scaffold. The deletion term is weighted by codegree, not just by the number
of exceptional pairs. -/
open Finset SimpleGraph Function
open scoped Classical
noncomputable section
namespace Erdos713.AliasLow
open Erdos713.Seq
variable {V : Type*} [Fintype V]
abbrev Three (V : Type*) := V × V × V

def at3 {A : Type*} (r : Three A) (f : A → V) : Three V := (f r.1, f r.2.1, f r.2.2)

private lemma pinned {thin : Bool} (G : SimpleGraph V) {D : ℕ} (hD : 0 < D)
    (hn : nv V ≤ D^2) (hd : ∀ v, (nbr G v).card ≤ D) (r : Three Role) (b : Finset (Three V))
    (o : Role) {k : ℕ} (hw : work thin Role.near {r.1,r.2.1,r.2.2} o.order ≤ k)
    (E : Finset (Role → V)) (hb : ∀ f ∈ E, at3 r f ∈ b)
    (hE : ∀ f ∈ E, Fits Role.near G f ∧ (thin = true → Thin Role.near G f)) :
    E.card ≤ 2^20 * D^k * b.card := by
  apply card_le_mul_card_image_of_maps_to (f := at3 r) hb
  intro a _; let F := E.filter fun f => at3 r f = a
  have hs (f : Role → V) (hf : f ∈ F) (g : Role → V) (hg : g ∈ F) :
      ∀ p ∈ ({r.1,r.2.1,r.2.2} : Finset Role), f p = g p := by
    have hfg := ((mem_filter.mp hf).2).trans ((mem_filter.mp hg).2).symm
    change at3 r f = at3 r g at hfg
    intro p hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl|rfl|rfl
    · exact congrArg Prod.fst hfg
    · exact congrArg (fun z => z.2.1) hfg
    · exact congrArg (fun z => z.2.2) hfg
  have h := sampling_fiber thin Role.near G D hn hd o.order _ F
    (fun v => Or.inr ((Role.order_spec o).2 v)) (fun f hf => hE f (mem_filter.mp hf).1) hs
  rw [(Role.order_spec o).1] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD hw))

def wedges (G : SimpleGraph V) : Finset (Three V) := (badPairs G).biUnion fun e =>
  (common G e.1 e.2).image fun W => (e.1,W,e.2)

lemma wedge_card (G : SimpleGraph V) : (wedges G).card ≤ defect G := by
  have h : (wedges G).card ≤ ∑ e ∈ badPairs G, cd G e.1 e.2 :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have := defect_spec G; omega

/-- Simultaneous transfer with explicit constants. `B` need not be symmetric. -/
theorem transfer (G : SimpleGraph V) (D : ℕ) (hD : 0 < D) (hn : nv V ≤ D^2)
    (hd : ∀ v, (nbr G v).card ≤ D) (E : Finset (Role → V))
    (hE : ∀ f ∈ E, Fits Role.near G f) (B : Finset (Three V))
    (hm : 8000 * (2^20 * D^18 * defect G + 2^20 * D^16 * B.card) < E.card) :
    ∃ f ∈ E, ∀ i j k, Role.free3 i j k → (f i, f j, f k) ∉ B := by
  let heavy (r : Three Role) (f : Role → V) : Prop := r.1 ∈ r.2.1.near ∧ r.2.2 ∈ r.2.1.near ∧
    r.1 ≠ r.2.2 ∧ 2 < cd G (f r.1) (f r.2.2)
  have loss₁ (r : Three Role) : (E.filter (heavy r)).card ≤ 2^20*D^18*defect G := by
    by_cases h : r.1 ∈ r.2.1.near ∧ r.2.2 ∈ r.2.1.near ∧ r.1 ≠ r.2.2
    · apply le_trans _ (Nat.mul_le_mul_left _ (wedge_card G))
      apply pinned (thin := false) G hD hn hd r _ r.2.1
        (Role.wedge_cert _ _ _ h.1 h.2.1 h.2.2)
      · intro f hf; obtain ⟨hf,_,_,_,hc⟩ := mem_filter.mp hf
        apply mem_biUnion.mpr; refine ⟨(f r.1,f r.2.2),mem_badPairs.mpr (Or.inr (by omega)),?_⟩
        exact mem_image.mpr ⟨f r.2.1,mem_common.mpr ⟨hE _ hf _ _ h.1,hE _ hf _ _ h.2.1⟩,rfl⟩
      · intro f hf; exact ⟨hE _ (mem_filter.mp hf).1,by simp⟩
    · have z : E.filter (heavy r) = ∅ := filter_false_of_mem fun f _ hf => h ⟨hf.1,hf.2.1,hf.2.2.1⟩
      simp [z]
  let F := E.filter fun f => ¬∃ r, heavy r f
  have cap (f : Role → V) (hf : f ∈ F) : Thin Role.near G f := by
    intro v p hp q hq hpq; exact le_of_not_gt fun h => (mem_filter.mp hf).2 ⟨(p,v,q),hp,hq,hpq,h⟩
  let hit (r : Three Role) (f : Role → V) := Role.free3 r.1 r.2.1 r.2.2 ∧ at3 r f ∈ B
  have loss₂ (r : Three Role) : (F.filter (hit r)).card ≤ 2^20*D^16*B.card := by
    by_cases h : Role.free3 r.1 r.2.1 r.2.2
    · obtain ⟨o,ho⟩ : ∃ o : Role, work true Role.near {r.1,r.2.1,r.2.2} o.order ≤ 16 := by
        rcases Role.thin_cert _ _ _ h with h|h|h <;> exact ⟨_,h⟩
      apply pinned G hD hn hd r B o ho
      · exact fun f hf => (mem_filter.mp hf).2.2
      · intro f hf; have hF := (mem_filter.mp hf).1
        exact ⟨hE _ (mem_filter.mp hF).1,fun _ => cap f hF⟩
    · have z : F.filter (hit r) = ∅ := filter_false_of_mem fun f _ hf => h hf.1
      simp [z]
  have h₁ := count_tests E heavy _ loss₁; have h₂ := count_tests F hit _ loss₂
  rw [show Fintype.card (Three Role) = 8000 by simp [Three,Fintype.card_prod,show Fintype.card Role = 20 by decide]] at h₁ h₂
  have h₃ := card_filter_add_card_filter_not (s := E) (fun f => ∃ r, heavy r f)
  change _ + F.card = E.card at h₃
  have h₄ := card_filter_add_card_filter_not (s := F) (fun f => ∃ r, hit r f)
  have hp : 0 < (F.filter fun f => ¬∃ r, hit r f).card := by rw [mul_add] at hm; omega
  obtain ⟨f,hf⟩ := card_pos.mp hp
  exact ⟨f,(mem_filter.mp (mem_filter.mp hf).1).1,fun i j k hh h => (mem_filter.mp hf).2 ⟨(i,j,k),hh,h⟩⟩

end Erdos713.AliasLow
