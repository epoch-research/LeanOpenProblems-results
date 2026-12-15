import Submission.Pentagon

/-! # Extracting a pentagon on vertices of high degree -/
open SimpleGraph Finset
namespace Erdos23.Pentagon
noncomputable section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
lemma no_three (h : G.CliqueFree 3) {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : False := by
  have hh := triangle G h x y z
  simp [a,hxy,hxz,hyz] at hh

omit [Fintype V] in
lemma mk_walk (S : V → Prop) {x y z u v : V}
    (hx : S x) (hy : S y) (hz : S z) (hu : S u) (hv : S v)
    (h1 : G.Adj x y) (h2 : G.Adj y z) (h3 : G.Adj z u) (h4 : G.Adj u v) (h5 : G.Adj v x) :
    ∃ c : I → V, (∀ i, S (c i)) ∧ (∀ i, G.Adj (c i) (c (i+1))) := by
  let c : I → V := fun i => if i = 0 then x else if i = 1 then y else
    if i = 2 then z else if i = 3 then u else v
  refine ⟨c,?_,?_⟩
  · intro i; fin_cases i <;> first | exact hx | exact hy | exact hz | exact hu | exact hv
  · intro i; fin_cases i <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

/-- The vertices at distance two (by walks) from any vertex in a pentagon-free graph
are independent. For a sufficiently dense core this alone produces a large cut. -/
lemma high_cycle (n : ℕ) (hb : Bad G n) (S : V → Prop)
    (hsize : sz (fun x => ¬ S x) ≤ (n:ℝ)/100)
    (hdeg : ∀ x, S x → 15*(n:ℝ)/8 ≤ d G x) :
    ∃ c : I → V, (∀ i, S (c i)) ∧ (∀ i, G.Adj (c i) (c (i+1))) := by
  classical
  have hN : (Fintype.card V : ℝ) = 5*n := by exact_mod_cast hb.card
  have hn : (0:ℝ) < n := by
    by_contra! h
    have he := le_antisymm h (Nat.cast_nonneg n)
    have h1 := hb.lower
    have h2 := hb.upper
    rw [he] at h1 h2
    linarith
  obtain ⟨v,hv⟩ : ∃ x, S x := by
    by_contra! hs
    have he : sz (fun x => ¬ S x) = (Fintype.card V : ℝ) := by simp [sz,hs]
    linarith only [hn,he,hN,hsize]
  obtain ⟨u,hu,hvu⟩ : ∃ x, S x ∧ G.Adj v x := by
    by_contra! he
    have hd : d G v ≤ sz (fun x => ¬S x) := by
      refine sum_le_sum fun x _ => ?_
      by_cases hx : S x
      · simp [a,hx,he x hx]
      · rw [yes hx]; exact a_le G _ _
    linarith only [hd,hdeg v hv,hn,hsize]
  let B (x : V) := ¬ S x
  let F (x : V) := ¬ G.Adj v x ∧ ¬ G.Adj u x
  have hF : sz F + d G v + d G u ≤ (Fintype.card V : ℝ) := by
    unfold sz d
    rw [← sum_add_distrib,← sum_add_distrib]
    have h1 (x : V) : ind (F x) + a G v x + a G u x ≤ 1 := by
      by_cases hx : G.Adj v x
      · have hy : ¬G.Adj u x := no_three G hb.tf hvu hx
        simp [a,F,hx,hy]
      · by_cases hy : G.Adj u x <;> simp [F,a,hx,hy]
    simpa using sum_le_sum (s:=univ) fun x _ => h1 x
  have hs : sz F ≤ 5*n/4 := by linarith only [hF,hdeg v hv,hdeg u hu,hN]
  by_contra hno
  let T (x : V) := S x ∧ ∃ z, S z ∧ G.Adj v z ∧ G.Adj z x
  have he (x y : V) (hx : S x) (hy : S y) (h : G.Adj x y) (ht : ¬ T x) (ht' : ¬ T y) :
      F x := ⟨fun hvx => ht' ⟨hy,x,hx,hvx,h⟩, fun hux => ht ⟨hx,u,hu,hvu,hux⟩⟩
  let f (x : V) := 1 - 2*ind (T x)
  have hf (x : V) : f x = 1 ∨ f x = -1 := by
    by_cases ht : T x <;> norm_num [f,ht]
  have est (x y : V) : a G x y * (1 + f x * f y) ≤
      2 * (ind (B x) + ind (B y) + ind (F x)*ind (F y)) := by
    have hp := mul_nonneg (zero_ind (F x)) (zero_ind (F y))
    have ub : 1 + f x * f y ≤ 2 := by
      rcases hf x with hx|hx <;> rcases hf y with hy|hy <;> norm_num [hx,hy]
    by_cases hxy : G.Adj x y
    · rw [show a G x y = 1 by simp [a,hxy],one_mul]
      by_cases hx : S x
      · by_cases hy : S y
        · by_cases ht : T x
          · have ht' : ¬ T y := by
              rintro ⟨_,b,hb',hvb,hby⟩
              obtain ⟨a,ha,hva,hax⟩ := ht.2
              exact hno (mk_walk G S hv ha hx hy hb' hva hax hxy hby.symm hvb.symm)
            have hz : 1 + f x * f y = 0 := by norm_num [f,ht,ht']
            linarith only [hp,hz,zero_ind (B x),zero_ind (B y)]
          · by_cases ht' : T y
            · have hz : 1 + f x * f y = 0 := by norm_num [f,ht,ht']
              linarith only [hp,hz,zero_ind (B x),zero_ind (B y)]
            · rw [yes (he x y hx hy hxy ht ht'),yes (he y x hy hx hxy.symm ht' ht)]
              linarith only [ub,zero_ind (B x),zero_ind (B y)]
        · have hz : ind (B y) = 1 := yes hy
          linarith only [hz,ub,hp,zero_ind (B x)]
      · have hz : ind (B x) = 1 := yes hx
        linarith only [hz,ub,hp,zero_ind (B y)]
    · rw [show a G x y = 0 by simp [a,hxy],zero_mul]
      linarith only [hp,zero_ind (B x),zero_ind (B y)]
  have bound := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => est x y
  have hf' (x : V) : -1 ≤ f x ∧ f x ≤ 1 := by rcases hf x with h|h <;> norm_num [h]
  have hl := hb.all f hf'
  change sz B ≤ _ at hsize
  have hs' : sz F * sz F ≤ (5*(n:ℝ)/4)*(5*(n:ℝ)/4) :=
    mul_self_le_mul_self (sz_nonneg _) hs
  unfold loss at hl
  unfold sz at hs' hsize
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,hN,← sum_mul] at bound
  linarith only [hl,bound,hs',mul_le_mul_of_nonneg_left hsize hn.le,sq_nonneg (n:ℝ)]

end
end Erdos23.Pentagon
