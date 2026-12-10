import Submission.OrderShaveSampling
import Submission.OrderShavePaths

/-! Short connections through the sampled vertices, avoiding previously used edges. -/
namespace EG.OrderTools
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

omit [Fintype V] in
private theorem choose_live {U C W : Finset V} (h : W.card < (C ∩ U).card) :
    ∃ w ∈ C, w ∈ U ∧ w ∉ W := by
  by_contra! hn
  have hs : C ∩ U ⊆ W := fun w hw => hn _ (mem_inter.mp hw).1 (mem_inter.mp hw).2
  exact (not_le_of_gt h) (card_le_card hs)

/-- Descend the layers associated to the first endpoint.  A predecessor never revisits
an interior vertex: when we prepend a vertex it is *outside* the preceding layer. -/
private theorem route_hits {E D : Ed V} {S U : Finset V} {a b : V} {t L q d : ℕ}
    (hU : U ⊆ S) (ha : a ∈ S) (hb : b ∈ S)
    (hHits : Hits E S U t L q) (hfull : layers E S t a L = S)
    (ha' : a ∉ heavy D S d) (hb' : b ∉ heavy D S d)
    (hbad : (heavy D S d).card ≤ d) (hq : 3*d < q) :
    Connects U (touching E U \ D) (L+2) a b := by
  let Z := heavy D S d
  let B := layers E S t a
  let R := touching E U \ D
  have hdeg (v : V) (hv : v ∈ S) (hz : v ∉ Z) : (nbr D v).card ≤ d :=
    le_of_not_gt (fun h => hz (mem_filter.mpr ⟨hv,h⟩))
  have pick {C : Finset V} (hc : q ≤ (C ∩ U).card) (v : V) (hv : v ∈ S) (hz : v ∉ Z) :
      ∃ w ∈ C, w ∈ U ∧ w ∉ Z ∧ w ∉ nbr D a ∧ w ∉ nbr D v := by
    let W := Z ∪ nbr D a ∪ nbr D v
    have hw : W.card ≤ 3*d := by
      have h1 := card_union_le Z (nbr D a); have h2 := card_union_le (Z ∪ nbr D a) (nbr D v)
      have h3 := hdeg a ha ha'; have h4 := hdeg v hv hz
      change Z.card ≤ d at hbad; dsimp [W]; omega
    obtain ⟨w,hw,hWU,hwW⟩ := choose_live ((hw.trans_lt hq).trans_le hc)
    simp only [W,mem_union,not_or] at hwW
    exact ⟨w,hw,hWU,hwW.1.1,hwW.1.2,hwW.2⟩
  have walk (i : ℕ) (hi : i ≤ L) (z : V) (hz : z ∈ B i) (hzU : z ∈ U)
      (hzZ : z ∉ Z) (hza : z ∉ nbr D a) : ∃ tail : List V,
      (z::tail).Nodup ∧ (∀ w ∈ z::tail, w ∈ U ∩ B i) ∧
      ed ((z::tail) ++ [a]) ⊆ R ∧ (z::tail).length ≤ i+1 := by
    induction i generalizing z with
    | zero =>
      have he : s(z,a) ∈ E := Sym2.eq_swap ▸ mem_nbr.mp (mem_inter.mp hz).1
      have hd : s(z,a) ∉ D := fun h => hza (mem_nbr.mpr (Sym2.eq_swap ▸ h))
      have hR : s(z,a) ∈ R := mem_sdiff.mpr ⟨mem_touching.mpr ⟨he,Or.inl hzU⟩,hd⟩
      exact ⟨[],by simp,by simpa using mem_inter.mpr ⟨hzU,hz⟩,by simpa [ed,links] using hR,by simp⟩
    | succ i ih =>
      have hstep : B i ⊆ B (i+1) := layers_step ..
      have hi' : i ≤ L := by omega
      by_cases hin : z ∈ B i
      · obtain ⟨tail,hn,ht,he,hl⟩ := ih hi' z hin hzU hzZ hza
        exact ⟨tail,hn,fun w hw => (inter_subset_inter (by rfl) hstep) (ht w hw),he,by omega⟩
      · have hrich := mem_filter.mp ((mem_union.mp hz).resolve_left hin)
        obtain ⟨w,hw,hwU,hwZ,hwa,hwz⟩ := pick (hHits.2 a ha i hi' z (hU hzU) hrich.2) z (hU hzU) hzZ
        obtain ⟨tail,hn,ht,he,hl⟩ := ih hi' w (mem_inter.mp hw).2 hwU hwZ hwa
        have hne : z ∉ w::tail := fun h => hin (mem_inter.mp (ht z h)).2
        have hR : s(z,w) ∈ R := mem_sdiff.mpr ⟨mem_touching.mpr ⟨mem_nbr.mp (mem_inter.mp hw).1,Or.inl hzU⟩,
          fun h => hwz (mem_nbr.mpr h)⟩
        refine ⟨w::tail,List.nodup_cons.mpr ⟨hne,hn⟩,?_,?_,by simpa only [List.length_cons] using Nat.succ_le_succ hl⟩
        · intro v hv; rcases List.mem_cons.mp hv with rfl | hv
          · exact mem_inter.mpr ⟨hzU,hz⟩
          · exact (inter_subset_inter (by rfl) hstep) (ht _ hv)
        · change ed (z::w::(tail++[a])) ⊆ R
          rw [ed_cons_cons]
          exact insert_subset_iff.mpr ⟨hR,he⟩
  obtain ⟨z,hz,hzU,hzZ,hza,hzb⟩ := pick (hHits.1 b hb) b hb hb'
  have hzB : z ∈ B L := by change z ∈ layers E S t a L; rw [hfull]; exact (mem_inter.mp hz).2
  obtain ⟨tail,hn,ht,he,hl⟩ := walk L (le_refl _) z hzB hzU hzZ hza
  have hR : s(b,z) ∈ R := mem_sdiff.mpr ⟨mem_touching.mpr ⟨mem_nbr.mp (mem_inter.mp hz).1,Or.inr hzU⟩,
    fun h => hzb (mem_nbr.mpr h)⟩
  refine ⟨z::tail,by simp,hn,fun w hw => (mem_inter.mp (ht _ hw)).1,?_,by omega⟩
  change ed (b::z::(tail++[a])) ⊆ R
  rw [ed_cons_cons]
  exact insert_subset_iff.mpr ⟨hR,he⟩

theorem few_heavy {D : Ed V} {S : Finset V} {x : ℕ} (hx : 2 ≤ x) (hD : D.card ≤ x^111) :
    (heavy D S (x^60)).card ≤ x^60 := by
  have hx0 : 0 < x := by omega
  apply Nat.le_of_mul_le_mul_left (c := x^60) _ (pow_pos hx0 _)
  refine (heavy_bound ..).trans ((Nat.mul_le_mul_left _ hD).trans ?_)
  rw [← pow_add]; have h : 2*x^111 ≤ x^112 := by simpa [two_mul] using (add_pow_bound hx (le_refl (x^111)) (le_refl _))
  exact h.trans (pow_mono_exp hx0 (by decide))

/-- Numerical form of the routing lemma for `n ≤ x^100`. -/
theorem route_piece {E : Ed V} {S U : Finset V} {x : ℕ} (hx : 1000 ≤ x)
    (hn : S.card ≤ x^100) (hn' : 2 ≤ S.card) (he : Expands E S (x^97)) (hU : U ⊆ S)
    (hHits : Hits E S U (x^92) (x^8+1) (x^61)) {D : Ed V} (hD : D.card ≤ x^111)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (ha' : a ∉ heavy D S (x^60)) (hb' : b ∉ heavy D S (x^60)) :
    Connects U (touching E U \ D) (x^9) a b := by
  have hx0 : 0 < x := by omega
  have hx2 : 2 ≤ x := by omega
  have hdbl (i : ℕ) : 2*x^i ≤ x^(i+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hx2
  have ht : 2*x^92 ≤ x^97 := (hdbl 92).trans (pow_mono_exp hx0 (by decide))
  have hd : 4*(S.card*x^92) < x^97*x^97 := by
    have h' := prod_pow_bound (i := 1) (j := 192) (a := 4) (by simp; omega) (prod_pow_bound hn (le_refl (x^92)))
    rw [← pow_add]; exact h'.trans_lt (Nat.pow_lt_pow_right (by omega) (by decide))
  have hL : S.card < (x^8+1)*x^92 := by rw [Nat.succ_mul,← pow_add]; change S.card < x^100 + x^92; have := pow_pos hx0 92; omega
  have hq : 3*x^60 < x^61 := by rw [pow_succ' x 60]; exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hx0 _)
  have hK : x^8+1+2 ≤ x^9 := by
    have h3 : 3 ≤ x^8 := (show 3 ≤ x by omega).trans (by simpa using pow_mono_exp (i := 1) (j := 8) hx0 (by decide))
    have h9 : 2*x^8 ≤ x^9 := hdbl 8; omega
  obtain ⟨r,h1,h2,h3,h4,h5⟩ := route_hits hU ha hb hHits (layers_full he hn' ht hd hL ha)
    ha' hb' (few_heavy hx2 hD) hq
  exact ⟨r,h1,h2,h3,h4,h5.trans hK⟩

end EG.OrderTools
