import FormalConjecturesUtil

/-!
# Nonemptiness of the 3-Uniform Hypergraph Ramsey Set
-/

namespace Erdos564

open Combinatorics

/-- Off-diagonal 3-uniform Ramsey property on subsets of `Fin m`. -/
def HasRamseyProperty3 (N s t : ℕ) : Prop :=
  ∀ {m : ℕ} (c : Finset (Fin m) → Bool) (V : Finset (Fin m)), N ≤ V.card →
    (∃ S ⊆ V, S.card = s ∧ ∀ e ⊆ S, e.card = 3 → c e = false) ∨
    (∃ S ⊆ V, S.card = t ∧ ∀ e ⊆ S, e.card = 3 → c e = true)

lemma HasRamseyProperty3.mono {N N' s t : ℕ} (hNN' : N ≤ N') (h : HasRamseyProperty3 N s t) :
    HasRamseyProperty3 N' s t := by
  intro m c V hV
  exact h c V (hNN'.trans hV)

lemma hasRamseyProperty3_le_two_left {s : ℕ} (hs : s ≤ 2) (t : ℕ) :
    HasRamseyProperty3 s s t := by
  intro m c V hV
  obtain ⟨S, hSV, hScard⟩ := Finset.exists_subset_card_eq hV
  refine Or.inl ⟨S, hSV, hScard, ?_⟩
  intro e he hecard
  have : e.card ≤ S.card := Finset.card_le_card he
  omega

lemma hasRamseyProperty3_le_two_right (s : ℕ) {t : ℕ} (ht : t ≤ 2) :
    HasRamseyProperty3 t s t := by
  intro m c V hV
  obtain ⟨S, hSV, hScard⟩ := Finset.exists_subset_card_eq hV
  refine Or.inr ⟨S, hSV, hScard, ?_⟩
  intro e he hecard
  have : e.card ≤ S.card := Finset.card_le_card he
  omega

private lemma mono3_insert {m : ℕ} {c : Finset (Fin m) → Bool} {b : Bool}
    {S : Finset (Fin m)} (hSmono : ∀ e ⊆ S, e.card = 3 → c e = b)
    {v : Fin m} (hvS : v ∉ S)
    (hvAdj : ∀ d ⊆ S, d.card = 2 → c (insert v d) = b) :
    ∀ e ⊆ insert v S, e.card = 3 → c e = b := by
  classical
  intro e he hecard
  by_cases hve : v ∈ e
  · have h_eq : insert v (e.erase v) = e := Finset.insert_erase hve
    have h_sub : e.erase v ⊆ S := by
      intro x hx
      have hx_in : x ∈ insert v S := he (Finset.mem_of_mem_erase hx)
      rcases Finset.mem_insert.mp hx_in with rfl | hxS
      · exact False.elim (Finset.notMem_erase _ _ hx)
      · exact hxS
    have h_card2 : (e.erase v).card = 2 := by
      have := Finset.card_erase_of_mem hve
      omega
    rw [← h_eq]
    exact hvAdj (e.erase v) h_sub h_card2
  · have h_sub : e ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp (he hx) with rfl | hxS
      · exact False.elim (hve hx)
      · exact hxS
    exact hSmono e h_sub hecard

lemma HasRamseyProperty3.step {Ns Nt s t : ℕ}
    (hs : HasRamseyProperty3 Ns s (t + 1))
    (ht : HasRamseyProperty3 Nt (s + 1) t) :
    HasRamseyProperty3 (Nat.choose (Ns + Nt) Ns + 1) (s + 1) (t + 1) := by
  classical
  intro m c V hV
  have hVpos : 0 < V.card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hVpos
  set W := V.erase v
  have hWsub : W ⊆ V := Finset.erase_subset v V
  have hvnW : v ∉ W := Finset.notMem_erase v V
  have hWcard : Nat.choose (Ns + Nt) Ns ≤ W.card := by
    have hW_eq : W.card = V.card - 1 := Finset.card_erase_of_mem hv
    omega
  let c2 : Finset (Fin m) → Bool := fun d => c (insert v d)
  have h2 := Diagonal.hasRamseyProperty_choose Ns Nt c2 W hWcard
  rcases h2 with ⟨A, hAW, hAcard, hAmono⟩ | ⟨B, hBW, hBcard, hBmono⟩
  · rcases hs c A (by omega) with ⟨S, hSA, hScard, hSmono⟩ | ⟨S, hSA, hScard, hSmono⟩
    · have hvS : v ∉ S := fun h => hvnW (hAW (hSA h))
      refine Or.inl ⟨insert v S, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact hv
        · exact hWsub (hAW (hSA hxS))
      · rw [Finset.card_insert_of_notMem hvS, hScard]
      · exact mono3_insert hSmono hvS (fun d hd hd2 => hAmono d (hd.trans hSA) hd2)
    · exact Or.inr ⟨S, hSA.trans (hAW.trans hWsub), hScard, hSmono⟩
  · rcases ht c B (by omega) with ⟨S, hSB, hScard, hSmono⟩ | ⟨S, hSB, hScard, hSmono⟩
    · exact Or.inl ⟨S, hSB.trans (hBW.trans hWsub), hScard, hSmono⟩
    · have hvS : v ∉ S := fun h => hvnW (hBW (hSB h))
      refine Or.inr ⟨insert v S, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact hv
        · exact hWsub (hBW (hSB hxS))
      · rw [Finset.card_insert_of_notMem hvS, hScard]
      · exact mono3_insert hSmono hvS (fun d hd hd2 => hBmono d (hd.trans hSB) hd2)

theorem exists_hasRamseyProperty3 (s t : ℕ) : ∃ N, HasRamseyProperty3 N s t := by
  suffices h : ∀ n s t, s + t = n → ∃ N, HasRamseyProperty3 N s t by
    exact h (s + t) s t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s t hst
    by_cases hs : s ≤ 2
    · exact ⟨s, hasRamseyProperty3_le_two_left hs t⟩
    · by_cases ht : t ≤ 2
      · exact ⟨t, hasRamseyProperty3_le_two_right s ht⟩
      · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        obtain ⟨Ns, hNs⟩ := ih (s' + (t' + 1)) (by omega) s' (t' + 1) rfl
        obtain ⟨Nt, hNt⟩ := ih ((s' + 1) + t') (by omega) (s' + 1) t' rfl
        exact ⟨Nat.choose (Ns + Nt) Ns + 1, HasRamseyProperty3.step hNs hNt⟩

theorem hypergraphRamsey3_set_nonempty (n : ℕ) :
    { m | ∀ (c : Finset (Fin m) → Bool),
      ∃ (S : Finset (Fin m)), S.card = n ∧
        ∃ (color : Bool), ∀ (e : Finset (Fin m)), e ⊆ S → e.card = 3 → c e = color }.Nonempty := by
  obtain ⟨N, hN⟩ := exists_hasRamseyProperty3 n n
  refine ⟨N, fun c => ?_⟩
  have hV : N ≤ (Finset.univ : Finset (Fin N)).card := by simp
  rcases hN c Finset.univ hV with ⟨S, _, hScard, hSmono⟩ | ⟨S, _, hScard, hSmono⟩
  · exact ⟨S, hScard, false, hSmono⟩
  · exact ⟨S, hScard, true, hSmono⟩

end Erdos564
