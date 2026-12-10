import Submission.AnnularTiles

/-! Post-cover theorem for a single complex control parameter, rational row/column
scores, and finite actual marks. The only metric hypothesis is the annulus provider
in `Provides`; the density hypothesis is global on the original marks. -/
namespace Erdos104.AnnularTiles
open AnnularPhase Finset
noncomputable section
open Classical in
/-- Finite geometric provider consumed by the score theorem. Captured labels in different
windows need *not* be disjoint, and expanded windows need only have bounded overlap. -/
def Provides (d s : ℕ) := ∀ K : ℕ, 0 < K → ∀ C : Finset ℂ, s*K ≤ C.card →
  ∃ (j : ℕ) (w : Fin j → Window) (labels : Fin j → Finset ℂ), j*K ≤ s*C.card ∧
    (∀ i, (labels i).card ≤ s*K ∧ labels i ⊆ C ∧ ∀ z∈labels i, (w i).contains z) ∧
    C.card ≤ s*(∑ i, (labels i).card) ∧ ∀ z, (univ.filter fun i => (w i).guard (2*d) z).card ≤ s

variable {A B E : Type*}

private lemma load_split [DecidableEq E] (X : Finset E) (p : E → ℂ) (C : Finset ℂ)
    (maps : ∀ e∈X, p e∈C) : (∑ z∈C, (X.filter fun e => p e=z).card) = X.card := by
  classical
  rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr maps]

private lemma hot_levels [DecidableEq E] (X : Finset E) (p : E → ℂ) (C : Finset ℂ)
    {q μ n : ℕ} (hn : 0 < n) (hc : C.card ≤ n) (hm : n^2 ≤ q*X.card)
    (maps : ∀ e∈X, p e∈C) (cap : ∀ z∈C, (X.filter fun e => p e=z).card ≤ μ*n) :
    ∃ S ⊆ C, n ≤ (2*q*μ)*S.card ∧ ∀ T ⊆ S, T.card*n ≤ 2*q*(X.filter fun e=>p e∈T).card := by
  classical
  let m := fun z => (X.filter fun e => p e=z).card
  let P := fun z => n ≤ 2*q*m z
  let S := C.filter P
  let V := C.filter fun z => ¬P z
  have hsplit : (∑ z∈S, 2*q*m z) + (∑ z∈V, 2*q*m z) = 2*q*X.card := by
    rw [←load_split X p C maps,mul_sum]; apply sum_filter_add_sum_filter_not
  have hV : (∑ z∈V, 2*q*m z) ≤ n^2 := calc
    _ ≤ ∑ _z∈V, n := sum_le_sum fun z hz => (not_le.mp (mem_filter.mp hz).2).le
    _ ≤ n*n := by simp only [sum_const,nsmul_eq_mul]; gcongr; exact (card_filter_le ..).trans hc
    _ = _ := by ring
  have hS : (∑ z∈S, 2*q*m z) ≤ S.card*(2*q*μ*n) := by
    suffices H : ∀ z∈S, 2*q*m z ≤ 2*q*μ*n by simpa using sum_le_sum H
    intro z hz
    calc
      2*q*m z ≤ 2*q*(μ*n) := Nat.mul_le_mul_left _ (cap z (mem_filter.mp hz).1)
      _ = _ := by ring
  have hbig : n ≤ (2*q*μ)*S.card := by
    apply Nat.le_of_mul_le_mul_right (c:=n) _ hn
    rw [show n*n=n^2 by ring,show (2*q*μ*S.card)*n = S.card*(2*q*μ*n) by ring]
    rw [Nat.mul_assoc 2 q] at hsplit
    omega
  refine ⟨S,filter_subset ..,hbig,?_⟩
  intro T hT
  rw [←sum_card_fiberwise_eq_card_filter,mul_sum]
  have hh := sum_le_sum (s:=T) (f:=fun _ => n) (g:=fun z => 2*q*m z) (fun z hz => (mem_filter.mp (hT hz)).2)
  simpa [m] using hh

/-- Two cap directions suffice: for each fixed control value and row/column label,
there are at most `μ` marks. No rectangularity of the input is assumed. -/
private lemma restricted [DecidableEq A] [DecidableEq E] (X : Finset E) (p : E → ℂ) (a : E → A)
    (C : Finset ℂ) (i : A) {μ : ℕ} (cap : ∀ z, (X.filter fun e => a e=i ∧ p e=z).card ≤ μ) :
    ((X.filter fun e => p e∈C).filter fun e => a e=i).card ≤ μ*C.card := by
  classical
  apply card_le_mul_card_image_of_maps_to (f:=p) (t:=C) (fun e he => (mem_filter.mp (mem_filter.mp he).1).2)
  intro z _
  exact (card_le_card (fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).1,
    (mem_filter.mp (mem_filter.mp he).1).2,(mem_filter.mp he).2⟩)).trans (cap z)

/-- Bundle the uniformity constants: score degree, trial count, ply, denominator of
input density, and pair cap with the control parameter. -/
def level_bound (d s q μ : ℕ) := 1+d+(trials (2*d)).card+s+μ*s+4*q^2*μ*s

/-- Finite rational-score conclusion. The number of allowed vertices in each tile and
its common catalogue is bounded by a constant times `k`, independently of the target
number of repeats. The geometric cover is requested only at ONE scale on the heavy levels. -/
theorem rational_tiles [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {d s q μ J k n : ℕ} (geom : Provides d s) (hk : 0 < k)
    (X : Finset E) (a : E → A) (b : E → B) (p : E → ℂ) (C : Finset ℂ) (f : A → Score) (g : B → Score)
    (df : ∀ i, (f i).complexity d) (dg : ∀ i, (g i).complexity d)
    (ha : Fintype.card A ≤ n) (hb : Fintype.card B ≤ n) (hc : C.card ≤ n)
    (am : ∀ i z, (X.filter fun e => a e=i ∧ p e=z).card ≤ μ)
    (bm : ∀ i z, (X.filter fun e => b e=i ∧ p e=z).card ≤ μ)
    (maps : ∀ e∈X, p e∈C) (good : ∀ e∈X, (f (a e)).N (g (b e)) ≠ 0 ∧ (f (a e)).eval (p e)=(g (b e)).eval (p e))
    (mass : n^2 ≤ q*X.card)
    (nsize : let L := level_bound d s q μ
      (threshold L J + 2*q*μ*s*grain L)*k ≤ n) :
    let L := level_bound d s q μ
    ∃ roster ⊆ C, roster.card ≤ s*grain L*k ∧ ∃ T : Finset (Finset E), T.card=J ∧
      (∀ V∈T, V ⊆ X ∧ V.image p ⊆ roster ∧ k^2 ≤ V.card ∧ (V.image a).card ≤ width L*k ∧ (V.image b).card ≤ width L*k) ∧
      ∀ V∈T, ∀ V'∈T, V ≠ V' → Disjoint (V.image a) (V'.image a) ∧ Disjoint (V.image b) (V'.image b) := by
  classical
  let L := level_bound d s q μ
  let K := grain L*k
  change (threshold L J + 2*q*μ*s*grain L)*k ≤ n at nsize
  have nlarge : threshold L J*k ≤ n := (Nat.mul_le_mul_right k (Nat.le_add_right ..)).trans nsize
  have hn : 0 < n := (Nat.mul_pos (n:=threshold L J) (by unfold threshold; omega) hk).trans_le nlarge
  have hL : 0 < L := by dsimp only [L, level_bound]; omega
  have hmu : μ*s ≤ L := by dsimp only [L,level_bound]; omega
  have hs : s ≤ L := by dsimp only [L,level_bound]; omega
  have hzcap (z) (_ : z∈C) : (X.filter fun e => p e=z).card ≤ μ*n := by
    refine (card_le_mul_card_image_of_maps_to (f:=a) (t:=univ) (fun _ _ => mem_univ _) μ (fun i _ => ?_)).trans (Nat.mul_le_mul_left _ ha)
    exact (card_le_card (fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2,(mem_filter.mp (mem_filter.mp he).1).2⟩)).trans (am i z)
  obtain ⟨S,hSC,hS,htrue⟩ := hot_levels X p C hn hc mass maps hzcap
  have hK : s*K ≤ S.card := by
    have h0 : 0 < 2*q*μ := Nat.pos_of_mul_pos_right (hn.trans_le hS)
    refine Nat.le_of_mul_le_mul_left (c:=2*q*μ) ((le_trans ?_ nsize).trans hS) h0
    dsimp only [K]; rw [←Nat.mul_assoc,←Nat.mul_assoc]; gcongr; exact Nat.le_add_left ..
  obtain ⟨N,w,ro,hw,local',cover,ply⟩ := geom K (Nat.mul_pos (by unfold grain; positivity) hk) S hK
  let D : Deck A B E (Fin N) := ⟨w,fun i => X.filter fun e => p e∈ro i,a,b,p,f,g⟩
  have hwi : (univ : Finset (Fin N)).card*K ≤ L*n := by
    rw [card_univ,Fintype.card_fin]; exact hw.trans (Nat.mul_le_mul hs ((card_le_card hSC).trans hc))
  have hgal (i : Fin N) : (ro i).card * n ≤ 2*q*(D.X i).card := htrue _ (local' i).2.1
  have gd : n^2 ≤ L*(∑ i, (D.X i).card) := calc
    n^2 = n*n := by ring
    _ ≤ (2*q*μ)*S.card*n := Nat.mul_le_mul_right _ hS
    _ ≤ (2*q*μ)*(s*(∑ i,(ro i).card))*n := by gcongr
    _ = (2*q*μ*s)*(∑ i, (ro i).card*n) := by rw [←sum_mul]; ring
    _ ≤ (2*q*μ*s)*(∑ i,2*q*(D.X i).card) := Nat.mul_le_mul_left _ (sum_le_sum fun i _ => hgal i)
    _ = (4*q^2*μ*s)*(∑ i,(D.X i).card) := by rw [←mul_sum]; ring
    _ ≤ _ := by gcongr; dsimp only [L,level_bound]; omega
  have hcap (i : Fin N) : μ*(ro i).card ≤ cap L*k := calc
    _ ≤ μ*(s*K) := Nat.mul_le_mul_left _ (local' i).1
    _ = (μ*s)*grain L*k := by dsimp only [K]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmu)
  have hA : ∀ j∈univ, ∀ i, ((D.X j).filter fun e => D.row e=i).card ≤ cap L*k :=
    fun j _ i => (restricted X p a (ro j) i (am i)).trans (hcap j)
  have hB : ∀ j∈univ, ∀ i, ((D.X j).filter fun e => D.col e=i).card ≤ cap L*k :=
    fun j _ i => (restricted X p b (ro j) i (bm i)).trans (hcap j)
  obtain ⟨j,_,T,hJ,hV,dis⟩ := D.packing univ hL hk nlarge hwi (by dsimp only [L,level_bound]; omega : (trials (2*d)).card ≤ L)
    (by dsimp only [L,level_bound]; omega) ha hb gd df dg (fun z => (ply z).trans hs)
    (fun j _ e he => ⟨(local' j).2.2 _ (mem_filter.mp he).2,good _ (mem_filter.mp he).1⟩) hA hB
  refine ⟨ro j,(local' j).2.1.trans hSC,?_,T,hJ,?_,dis⟩
  · simpa only [K,Nat.mul_assoc] using (local' j).1
  · intro V ht
    obtain ⟨sub,tr⟩ := hV V ht
    refine ⟨sub.trans (filter_subset ..),?_,tr⟩
    intro z hz; obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp (sub he)).2

end
end Erdos104.AnnularTiles
