import Submission.Proof713.AliasUICore

/-! Finite simultaneous peeling for seven colored links. The point weights may
be *any* common lower bounds on their seven remaining degrees. -/
open SimpleGraph Finset Function
open scoped Classical
noncomputable section
namespace Erdos713.AliasUI
open Alias Erdos713.Seq
variable {V : Type*} [Fintype V]

private theorem peelAux (G : SimpleGraph V) (hf : H.Free G) (a : I → V) (ha : Injective a) :
    ∀ m : ℕ, ∀ (X : Finset V) (Y : I → Finset V) (b : V → ℕ),
    X.card + ∑ i, (Y i).card = m → (∀ i, Y i ⊆ nbr G (a i)) →
    (∀ x ∈ X, ∀ i, b x ≤ ((Y i) ∩ nbr G x).card) →
    ∑ x ∈ X, b x ≤ 86 * m := by
  classical
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
    intro X Y b hm hpen hb
    rcases X.eq_empty_or_nonempty with rfl|hx
    · simp
    by_cases hlow : ∃ x ∈ X, ∃ i, ((Y i) ∩ nbr G x).card ≤ 86
    · obtain ⟨x,hx,i,hi⟩ := hlow
      have hb₁ := (hb x hx i).trans hi
      have hc := card_erase_add_one hx
      have h := ih ((X.erase x).card + ∑ i, (Y i).card) (by omega) (X.erase x) Y b rfl hpen
        (fun z hz => hb z (mem_of_mem_erase hz))
      have hs := sum_erase_add X b hx
      omega
    have hcX : ∀ x ∈ X, ∀ i, 86 < ((Y i) ∩ nbr G x).card := by
      intro x hx i; exact lt_of_not_ge (fun h => hlow ⟨_,hx,_,h⟩)
    obtain ⟨i,y,hy,hlowY⟩ : ∃ i, ∃ y ∈ Y i, (X ∩ nbr G y).card ≤ 86 := by
      by_contra! h
      exact not_free_of_core G a ha X Y hx hpen hcX h hf
    -- Delete one *color copy* of y; the underlying label may remain in other pencils.
    let U (j : I) := if j = i then (Y i).erase y else Y j
    have Ui : U i = (Y i).erase y := if_pos rfl
    have Uj {j} (hj : j ≠ i) : U j = Y j := if_neg hj
    have hd : (∑ j, (U j).card) + 1 = ∑ j, (Y j).card := by
      have eq : (∑ j ∈ univ.erase i, (U j).card) = ∑ j ∈ univ.erase i, (Y j).card :=
        sum_congr rfl fun j hj => congrArg card (Uj (mem_erase.mp hj).1)
      have h₁ := sum_erase_add univ (fun j => (U j).card) (mem_univ i)
      have h₂ := sum_erase_add univ (fun j => (Y j).card) (mem_univ i)
      rw [Ui] at h₁; have := card_erase_add_one hy; omega
    let loss (x : V) : ℕ := if x ∈ nbr G y then 1 else 0
    let b' (x : V) := b x - loss x
    have hpen' (j) : U j ⊆ nbr G (a j) := by
      by_cases h : j = i
      · subst j; rw [Ui]; exact (erase_subset ..).trans (hpen _)
      · rw [Uj h]; exact hpen j
    have hb' : ∀ x ∈ X, ∀ j, b' x ≤ (U j ∩ nbr G x).card := by
      intro x hx j
      by_cases hj : j = i
      · subst j; rw [Ui, erase_inter]
        have h := hb x hx i
        by_cases hxy : x ∈ nbr G y
        · have hh := card_erase_add_one (mem_inter.mpr ⟨hy, mem_nbr.mpr (mem_nbr.mp hxy).symm⟩)
          simp only [b', loss, if_pos hxy]; omega
        · have hh : y ∉ Y i ∩ nbr G x := fun h => hxy (mem_nbr.mpr (mem_nbr.mp (mem_inter.mp h).2).symm)
          rw [erase_eq_of_notMem hh]; exact (Nat.sub_le ..).trans h
      · rw [Uj hj]; exact (Nat.sub_le ..).trans (hb x hx j)
    have h := ih (X.card + ∑ j, (U j).card) (by omega) X U b' rfl hpen' hb'
    have hloss : (∑ x ∈ X, loss x) ≤ 86 := by
      simpa only [loss, sum_boole, Nat.cast_id, filter_mem_eq_inter] using
        (show (X ∩ nbr G y).card ≤ 86 from hlowY)
    have hb₁ := sum_le_sum (s := X) (fun x _ => show b x ≤ b' x + loss x by dsimp [b']; omega)
    rw [sum_add_distrib] at hb₁; omega

/-- If every corner is `K`-rich to each of seven distinct anchors, the surviving
corner mass is charged to points or color-copies of lines in those pencils. -/
theorem seven_peel (G : SimpleGraph V) (hf : H.Free G) (a : I → V) (ha : Injective a)
    (X : Finset V) (K : ℕ) (hr : ∀ x ∈ X, ∀ i, K ≤ cd G (a i) x) :
    X.card * K ≤ 86 * (X.card + ∑ i, (nbr G (a i)).card) := by
  simpa only [sum_const, smul_eq_mul] using peelAux G hf a ha _ X (fun i => nbr G (a i))
    (fun _ => K) rfl (fun _ => Subset.rfl) hr

end Erdos713.AliasUI
