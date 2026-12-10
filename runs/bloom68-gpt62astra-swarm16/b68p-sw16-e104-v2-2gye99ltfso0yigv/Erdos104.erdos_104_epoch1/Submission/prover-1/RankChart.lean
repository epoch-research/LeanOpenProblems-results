import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Erdos104.RankChart
variable {V : Type*}

def rank (S : Finset V) (f : V → ℝ → ℝ) (x y : ℝ) : ℕ := (S.filter fun v => f v x < y).card

lemma exists_span {S : Finset V} {f : V → ℝ → ℝ} {x y u v : ℝ}
    (h : rank S f x y = rank S f u v) (hit : ∃ a ∈ S, f a x = y) :
    ∃ a ∈ S, f a x ≤ y ∧ v ≤ f a u := by
  obtain ⟨a,ha,hea⟩ := hit
  have hstrict : (S.filter fun i => f i x < y) ⊂ (S.filter fun i => f i x ≤ y) := by
    apply (ssubset_iff_of_subset (monotone_filter_right S fun _ _ h => h.le)).mpr
    exact ⟨a, mem_filter.mpr ⟨ha, hea.le⟩, fun hc => (mem_filter.mp hc).2.ne hea⟩
  by_contra! no
  have sub : (S.filter fun i => f i x ≤ y) ⊆ (S.filter fun i => f i u < v) := by
    intro i hi; obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,no i hi hi'⟩
  exact (card_lt_card hstrict).not_ge ((card_le_card sub).trans h.ge)

def key (A B : Finset V) (f : V → ℝ → ℝ) (p : ℝ × ℝ) : ℕ × ℕ :=
  (rank A f p.1 p.2, rank B f p.1 p.2)

private lemma impossible {A B : Finset V} {f : V → ℝ → ℝ} {p q : ℝ × ℝ}
    (ord : ∀ a ∈ A, ∀ b ∈ B, StrictAnti fun t => f a t - f b t)
    (hp : ∃ a ∈ A, f a p.1 = p.2) (hq : ∃ b ∈ B, f b q.1 = q.2)
    (h : key A B f p = key A B f q) : ¬p.1 < q.1 := by
  obtain ⟨a,ha,ha1,ha2⟩ := exists_span (congrArg Prod.fst h) hp
  obtain ⟨b,hb,hb2,hb1⟩ := exists_span (congrArg Prod.snd h.symm) hq
  intro hlt
  have hdec := ord a ha b hb hlt
  dsimp at hdec
  linarith

theorem key_injOn (A B : Finset V) (f : V → ℝ → ℝ) (P : Set (ℝ × ℝ))
    (ord : ∀ a ∈ A, ∀ b ∈ B, StrictAnti fun t => f a t - f b t)
    (hA : ∀ p ∈ P, ∃ a ∈ A, f a p.1 = p.2) (hB : ∀ p ∈ P, ∃ b ∈ B, f b p.1 = p.2) :
    P.InjOn (key A B f) := by
  intro p hp q hq h
  obtain ⟨i,_,hi,hi'⟩ := exists_span (congrArg Prod.fst h) (hA p hp)
  obtain ⟨j,_,hj,hj'⟩ := exists_span (congrArg Prod.fst h.symm) (hA q hq)
  have he := le_antisymm (not_lt.mp (impossible ord (hA q hq) (hB p hp) h.symm))
    (not_lt.mp (impossible ord (hA p hp) (hB q hq) h))
  have hy : p.2=q.2 := by rw [he] at hi hj'; exact le_antisymm (hj'.trans hj) (hi'.trans hi)
  exact Prod.ext he hy

def crossingTime (Z : Finset ℝ) (t : ℝ) : ℕ :=
  (Z.filter (· < t)).card + (Z.filter (· ≤ t)).card

lemma crossingTime_mono (Z : Finset ℝ) : Monotone (crossingTime Z) := by
  intro t u h
  exact Nat.add_le_add (card_le_card (monotone_filter_right Z fun _ _ hz => hz.trans_le h))
    (card_le_card (monotone_filter_right Z fun _ _ hz => hz.trans h))

lemma crossingTime_lt {Z : Finset ℝ} {t u : ℝ} (h : t < u)
    (hit : ∃ z ∈ Z, z ∈ Set.Icc t u) : crossingTime Z t < crossingTime Z u := by
  obtain ⟨z,hz,h1,h2⟩ := hit
  let P := fun a : ℝ => Z.filter (· < a)
  let Q := fun a : ℝ => Z.filter (· ≤ a)
  have hP : P t ⊆ P u := monotone_filter_right Z fun _ _ h' => h'.trans h
  have hQ : Q t ⊆ Q u := monotone_filter_right Z fun _ _ h' => h'.trans h.le
  change (P t).card + (Q t).card < (P u).card + (Q u).card
  rcases h2.lt_or_eq with hl | he
  · apply Nat.add_lt_add_of_lt_of_le _ (card_le_card hQ)
    exact card_lt_card ((ssubset_iff_of_subset hP).mpr ⟨z,mem_filter.mpr ⟨hz,hl⟩,
      fun hz' => (not_lt_of_ge h1) (mem_filter.mp hz').2⟩)
  · apply Nat.add_lt_add_of_le_of_lt (card_le_card hP)
    exact card_lt_card ((ssubset_iff_of_subset hQ).mpr ⟨z,mem_filter.mpr ⟨hz,he.le⟩,
      fun hz' => h.not_ge (he ▸ (mem_filter.mp hz').2)⟩)

def clock (S : Finset V) (Z : V → V → Finset ℝ) (v : V) (t : ℝ) : ℕ :=
  ∑ w ∈ S, crossingTime (Z v w) t

lemma clock_mono (S : Finset V) (Z : V → V → Finset ℝ) (v : V) : Monotone (clock S Z v) :=
  fun _ _ h => sum_le_sum fun w _ => crossingTime_mono (Z v w) h

lemma clock_bound (S : Finset V) (Z : V → V → Finset ℝ) {v : V} {K : ℕ}
    (hZ : ∀ w ∈ S, (Z v w).card ≤ K) (t : ℝ) : clock S Z v t ≤ S.card*(2*K) := by
  apply le_trans (sum_le_card_nsmul S _ (2*K) ?_) (by simp)
  intro w hw
  exact (Nat.add_le_add (card_filter_le ..) (card_filter_le ..)).trans (by have := hZ w hw; omega)

private lemma flip_root (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) {t u : ℝ}
    (htu : t ≤ u) (h : ¬((f t < g t) ↔ (f u < g u))) :
    ∃ z ∈ Set.Icc t u, f z = g z := by
  suffices h' : (0 : ℝ) ∈ (fun x => f x-g x) '' Set.uIcc t u by
    simpa [Set.uIcc_of_le htu, Set.mem_image, sub_eq_zero] using h'
  apply intermediate_value_uIcc (hf.sub hg).continuousOn
  by_cases h1 : f t < g t <;> by_cases h2 : f u < g u <;> try simp_all
  · apply Set.mem_uIcc_of_le <;> linarith
  · apply Set.mem_uIcc_of_ge <;> linarith

lemma rank_clock {S : Finset V} {f : V → ℝ → ℝ} {Z : V → V → Finset ℝ} {v : V}
    (hf : ∀ w ∈ S, Continuous (f w)) (hv : Continuous (f v))
    (hZ : ∀ w ∈ S, ∀ z, w ≠ v → f w z = f v z → z ∈ Z v w)
    {t u : ℝ} (h : t ≤ u) :
    rank S f t (f v t) + clock S Z v t ≤ rank S f u (f v u) + clock S Z v u ∧
    rank S f u (f v u) + clock S Z v t ≤ rank S f t (f v t) + clock S Z v u := by
  simp only [rank, card_filter, clock, ← sum_add_distrib]
  constructor <;> apply sum_le_sum <;> intro w hw <;>
    (have hm := crossingTime_mono (Z v w) h
     by_cases he : (f w t < f v t) ↔ (f w u < f v u)
     · by_cases h' : f w t < f v t
       · simp only [if_pos h', if_pos (he.mp h')]; omega
       · simp only [if_neg h', if_neg (mt he.mpr h')]; omega
     · have htu : t < u := lt_of_le_of_ne h (by rintro rfl; simp at he)
       have hwv : w ≠ v := by rintro rfl; simp at he
       obtain ⟨z,hz,hfz⟩ := flip_root _ _ (hf w hw) hv h he
       have hlt := crossingTime_lt htu ⟨z,hZ w hw z hwv hfz,hz⟩
       split_ifs <;> omega)

def odo (A B : Finset V) (Z : V → V → Finset ℝ) (v : V) (t : ℝ) : ℕ :=
  clock A Z v t + clock B Z v t

lemma odo_bound (A B : Finset V) (Z : V → V → Finset ℝ) {v : V} {K : ℕ}
    (hZ : ∀ w ∈ A ∪ B, (Z v w).card ≤ K) (t : ℝ) : odo A B Z v t ≤ (A.card+B.card)*(2*K) := by
  rw [odo, Nat.add_mul]
  exact Nat.add_le_add (clock_bound A Z (fun w hw => hZ w (mem_union_left _ hw)) t)
    (clock_bound B Z (fun w hw => hZ w (mem_union_right _ hw)) t)

private lemma chart_mono_le {A B : Finset V} {f : V → ℝ → ℝ} {Z : V → V → Finset ℝ} {v : V}
    (hf : ∀ w ∈ A ∪ B, Continuous (f w)) (hv : Continuous (f v))
    (hZ : ∀ w ∈ A ∪ B, ∀ z, w ≠ v → f w z = f v z → z ∈ Z v w)
    {t u : ℝ} (h : t ≤ u) :
    Nat.dist (rank A f t (f v t)) (rank A f u (f v u)) ≤ Nat.dist (odo A B Z v t) (odo A B Z v u) ∧
    Nat.dist (rank B f t (f v t)) (rank B f u (f v u)) ≤ Nat.dist (odo A B Z v t) (odo A B Z v u) := by
  obtain ⟨h₁,h₂⟩ := rank_clock (S:=A) (fun w hw => hf w (mem_union_left _ hw)) hv
    (fun w hw => hZ w (mem_union_left _ hw)) h
  obtain ⟨h₃,h₄⟩ := rank_clock (S:=B) (fun w hw => hf w (mem_union_right _ hw)) hv
    (fun w hw => hZ w (mem_union_right _ hw)) h
  have ha := clock_mono A Z v h
  have hb := clock_mono B Z v h
  simp only [Nat.dist, odo]; omega

theorem rank_dist_le {A B : Finset V} {f : V → ℝ → ℝ} {Z : V → V → Finset ℝ} {v : V}
    (hf : ∀ w ∈ A ∪ B, Continuous (f w)) (hv : Continuous (f v))
    (hZ : ∀ w ∈ A ∪ B, ∀ z, w ≠ v → f w z = f v z → z ∈ Z v w) (t u : ℝ) :
    Nat.dist (rank A f t (f v t)) (rank A f u (f v u)) ≤ Nat.dist (odo A B Z v t) (odo A B Z v u) ∧
    Nat.dist (rank B f t (f v t)) (rank B f u (f v u)) ≤ Nat.dist (odo A B Z v t) (odo A B Z v u) := by
  rcases le_total t u with ht|hu
  · exact chart_mono_le hf hv hZ ht
  · obtain ⟨h₁,h₂⟩ := chart_mono_le hf hv hZ hu
    simpa only [Nat.dist_comm (rank _ f u _), Nat.dist_comm (odo A B Z v u)] using And.intro h₁ h₂

section extension
variable {I : Type*}

def interp (S : Finset I) (time val : I → ℕ) (k : ℕ) : ℕ :=
  if hs : S.Nonempty then S.inf' hs (fun i => val i + Nat.dist (time i) k) else 0

lemma interp_hit (S : Finset I) (time val : I → ℕ)
    (h : ∀ i ∈ S, ∀ j ∈ S, Nat.dist (val i) (val j) ≤ Nat.dist (time i) (time j))
    {i : I} (hi : i ∈ S) : interp S time val (time i) = val i := by
  simp only [interp, dif_pos (show S.Nonempty from ⟨_,hi⟩)]
  apply le_antisymm
  · simpa only [Nat.dist_self,Nat.add_zero] using (inf'_le (fun j => val j + Nat.dist (time j) (time i)) hi)
  · apply le_inf'; intro j hj
    exact (Nat.dist_tri_right (val j) (val i)).trans (Nat.add_le_add_left (h j hj i hi) _)

private lemma interp_tri (S : Finset I) (time val : I → ℕ) (k l : ℕ) :
    interp S time val k ≤ interp S time val l + Nat.dist l k := by
  by_cases hs : S.Nonempty
  · simp only [interp,dif_pos hs]
    obtain ⟨i,hi,he⟩ := exists_mem_eq_inf' hs (fun i => val i + Nat.dist (time i) l)
    rw [he]; exact (inf'_le (fun j => val j + Nat.dist (time j) k) hi).trans
      (by have := Nat.dist.triangle_inequality (time i) l k; omega)
  · simp [interp,hs]

theorem interp_dist_le (S : Finset I) (time val : I → ℕ) (k l : ℕ) :
    Nat.dist (interp S time val k) (interp S time val l) ≤ Nat.dist k l := by
  have h1 := interp_tri S time val k l; have h2 := interp_tri S time val l k
  simp only [Nat.dist] at *; omega

end extension

end Erdos104.RankChart
