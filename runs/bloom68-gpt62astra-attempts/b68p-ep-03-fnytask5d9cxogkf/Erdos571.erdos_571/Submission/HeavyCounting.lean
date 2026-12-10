import Submission.Framework

/-! # Pinning the second vertex of a heavy path -/

namespace E571.Heavy

variable {V : Type}

/-- Sum a uniform multiplicity bound over a finite set of keys. -/
theorem count_by {P T : Type} [DecidableEq T] (F : Finset P) (U : Finset T) (key : P → T)
    (hmap : ∀ p ∈ F, key p ∈ U) {b : ℕ}
    (hb : ∀ u ∈ U, (F.filter fun p => key p = u).card ≤ b) : F.card ≤ U.card * b := by
  calc F.card = ∑ u ∈ U, (F.filter fun p => key p = u).card := Finset.card_eq_sum_card_fiberwise hmap
       _ ≤ ∑ _u ∈ U, b := Finset.sum_le_sum hb
       _ = _ := by simp

def pref {k : ℕ} (p : Seq V (k+1)) : Seq V k := fun i => p i.castSucc
def suff {k : ℕ} (p : Seq V (k+1)) : Seq V k := fun i => p i.succ

theorem pref_last_ext {k : ℕ} {p q : Seq V (k+1)} (hp : pref p = pref q) (he : last p = last q) : p = q :=
  funext fun i => Fin.lastCases he (fun a => congrFun hp a) i

theorem first_suff_ext {k : ℕ} {p q : Seq V (k+1)} (he : first p = first q) (hp : suff p = suff q) : p = q :=
  funext fun i => Fin.cases he (fun a => congrFun hp a) i

theorem pref_path {G : SimpleGraph V} {k : ℕ} {p : Seq V (k+1)} (h : IsPath G p) : IsPath G (pref p) :=
  ⟨h.1.comp (Fin.castSucc_injective _), fun i => h.2 i.castSucc⟩

theorem suff_path {G : SimpleGraph V} {k : ℕ} {p : Seq V (k+1)} (h : IsPath G p) : IsPath G (suff p) :=
  ⟨h.1.comp (Fin.succ_injective _), fun i => h.2 i.succ⟩

theorem pref_mem {k : ℕ} {A : Finset (Seq V (k+1))} {p : Seq V (k+1)} (hp : p ∈ A) :
    pref p ∈ segments A 0 k (by omega) := by
  classical
  have he : seg p 0 k (by omega) = pref p := funext fun i => congrArg p (Fin.ext (Nat.zero_add _))
  exact Finset.mem_image.mpr ⟨p,hp,he⟩

theorem suff_mem {k : ℕ} {A : Finset (Seq V (k+1))} {p : Seq V (k+1)} (hp : p ∈ A) :
    suff p ∈ segments A 1 k (by omega) := by
  classical
  have he : seg p 1 k (by omega) = suff p := funext fun i => congrArg p (Fin.ext (Nat.one_add _))
  exact Finset.mem_image.mpr ⟨p,hp,he⟩

/-- Extending a path from a specified start set costs at most `Δ` at each step. -/
theorem from_bound [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hmax : ∀ x, G.degree x ≤ Δ) (X : Finset V) {k : ℕ} (F : Finset (Seq V k))
    (hF : ∀ p ∈ F, IsPath G p ∧ first p ∈ X) : F.card ≤ X.card * Δ^k := by
  classical
  induction k with
  | zero =>
    simp only [pow_zero, Nat.mul_one]
    apply Finset.card_le_card_of_injOn first (fun p hp => (hF p hp).2)
    intro p _ q _ he
    funext i
    have : i = 0 := Fin.ext (by omega)
    subst i
    exact he
  | succ k ih =>
    let B := F.image pref
    have hB := ih B (by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      exact ⟨pref_path (hF p hp).1, (hF p hp).2⟩)
    have h : F.card ≤ B.card * Δ := by
      apply count_by F B pref (fun _ hp => Finset.mem_image_of_mem _ hp)
      intro q _
      apply le_trans _ (hmax (last q))
      apply Finset.card_le_card_of_injOn last
      · intro p hp
        obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
        rw [← he]
        exact (G.mem_neighborFinset _ _).mpr ((hF p hp).1.2 (Fin.last k))
      · intro p hp r hr he
        exact pref_last_ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hr).2.symm) he
    simpa [pow_succ, mul_assoc] using h.trans (Nat.mul_le_mul_right Δ hB)

/-- `R` consists of distinct ordered rich pairs with a path pinned at `w`.
The multiplicity of the pin, unlike the full endpoint multiplicity, is bounded. -/
theorem pin_rich [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Q f L Δ d : ℕ} (hk : 0 < k) (hn : 0 < Fintype.card V) (hmax : ∀ x, G.degree x ≤ Δ)
    (A : Finset (Seq V (k+1))) (hA : A ⊆ paths G (k+1)) (hb : SegBound A k f)
    (hheavy : Fintype.card V * d^(k+1) ≤ Q * (heavy A L).card) :
    ∃ w : V, ∃ Y : Finset V, ∃ R : Finset (V × V),
      Y.card ≤ Δ^k ∧ R ⊆ G.neighborFinset w ×ˢ Y ∧
      (∀ a ∈ R, L < (endsFiber A a.1 a.2).card) ∧ d^(k+1) ≤ Q*(f+1)*R.card := by
  classical
  let : Nonempty V := Fintype.card_pos_iff.mp hn
  let P (w : V) := (heavy A L).filter fun p => first (suff p) = w
  obtain ⟨w, _, hm⟩ := Finset.univ.exists_max_image (fun w => (P w).card) Finset.univ_nonempty
  have hP : (heavy A L).card ≤ Fintype.card V * (P w).card := by
    simpa using count_by (heavy A L) Finset.univ (fun p => first (suff p)) (by simp) hm
  have hdP : d^(k+1) ≤ Q * (P w).card := by
    apply Nat.le_of_mul_le_mul_left _ hn
    exact (hheavy.trans (Nat.mul_le_mul_left Q hP)).trans_eq (by ac_rfl)
  let Y := (P w).image last
  let key (p : Seq V (k+1)) := (first p, last p)
  let R := (P w).image key
  have memP {p} (hp : p ∈ P w) : p ∈ A ∧ L < (endsFiber A (first p) (last p)).card ∧ first (suff p) = w := by
    obtain ⟨hh,hw⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hr⟩ := Finset.mem_filter.mp hh
    exact ⟨ha,hr,hw⟩
  have pathP {p} (hp : p ∈ P w) : IsPath G p := (Finset.mem_filter.mp (hA (memP hp).1)).2
  have hY : Y.card ≤ Δ^k := by
    let B := (P w).image suff
    have hB : B.card ≤ ({w} : Finset V).card * Δ^k := by
      apply from_bound hmax
      intro q hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      exact ⟨suff_path (pathP hp), Finset.mem_singleton.mpr (memP hp).2.2⟩
    have hsub : Y ⊆ B.image last := by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨suff p, Finset.mem_image_of_mem _ hp, rfl⟩
    simpa using (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hB)
  refine ⟨w,Y,R,hY, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_product.mpr
    refine ⟨(G.mem_neighborFinset _ _).mpr ?_, Finset.mem_image_of_mem _ hp⟩
    rw [← (memP hp).2.2]
    exact ((pathP hp).2 0).symm
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    exact (memP hp).2.1
  · have hR : (P w).card ≤ R.card * f := by
      apply count_by (P w) R key (fun _ hp => Finset.mem_image_of_mem _ hp)
      intro a _
      apply le_trans _ (hb 1 k (by omega) hk le_rfl w a.2)
      apply Finset.card_le_card_of_injOn suff
      · intro p hp
        obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨suff_mem (memP hp).1, (memP hp).2.2, congrArg Prod.snd he⟩
      · intro p hp q hq he
        exact first_suff_ext (congrArg Prod.fst ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)) he
    calc d^(k+1) ≤ Q * (R.card * f) := hdP.trans (Nat.mul_le_mul_left _ hR)
         _ = Q * f * R.card := by ac_rfl
         _ ≤ _ := by gcongr; omega

end E571.Heavy
