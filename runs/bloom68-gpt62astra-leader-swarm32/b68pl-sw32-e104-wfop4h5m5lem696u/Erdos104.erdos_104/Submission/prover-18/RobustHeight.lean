import Submission.HeightCover

/-! # Mean squared-chord height controls all site heights on a dense robust core -/

namespace Erdos104.HeightFrame
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

noncomputable def contained (T : Finset (Finset V)) (S : Finset V) := T.filter (· ⊆ S)
noncomputable def starAt (T : Finset (Finset V)) (i : V) := T.filter (i∈·)

/-- The pocket inequality follows by maximizing `edge count² / site count³`. -/
def Pocket (T : Finset (Finset V)) : Prop := ∀ S : Finset V,
  ((contained T S).card:ℝ)^2*(Fintype.card V:ℝ)^3 ≤ (T.card:ℝ)^2*(S.card:ℝ)^3

private lemma pocket_linear (T : Finset (Finset V)) (hp : Pocket T) (S : Finset V)
    {s : ℝ} (hs : 0 ≤ s) (hS : S.card ≤ (Fintype.card V:ℝ)*s^2) (hn : 0<Fintype.card V) :
    ((contained T S).card:ℝ)*(Fintype.card V:ℝ) ≤ s*T.card*S.card := by
  have hh := hp S
  have hx := mul_le_mul_of_nonneg_left hS (show 0≤(T.card:ℝ)^2*(S.card:ℝ)^2 by positivity)
  have hg : (((contained T S).card:ℝ)*(Fintype.card V:ℝ))^2*(Fintype.card V:ℝ) ≤
      ((s*T.card*S.card)^2 : ℝ)*(Fintype.card V:ℝ) := by nlinarith only [hh,hx]
  have hn' : 0 < (Fintype.card V:ℝ) := by exact_mod_cast hn
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp ((le_of_mul_le_mul_right hg hn'))

/-- Pocket implies minimum degree at least the mean number of edges per site. -/
lemma pocket_degree (T : Finset (Finset V)) (hp : Pocket T) (i : V) :
    T.card ≤ (starAt T i).card * Fintype.card V := by
  classical
  let S := univ.erase i
  have hn : 0<Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have hs : S.card + 1=Fintype.card V := by simpa [S] using card_erase_add_one (mem_univ i)
  have h1 : (S.card:ℝ) ≤ (Fintype.card V:ℝ)*1^2 := by norm_num; omega
  have h := pocket_linear T hp S zero_le_one h1 hn
  have he : contained T S = T \ starAt T i := by
    ext t; simp only [contained,starAt,mem_filter,mem_sdiff,S]
    simp only [Finset.subset_erase, subset_univ, true_and]
    tauto
  have hc := card_sdiff_add_card_eq_card (filter_subset (i∈·) T)
  change (T\starAt T i).card + (starAt T i).card = T.card at hc
  rw [he] at h
  have hcc : ((T\starAt T i).card:ℝ)+(starAt T i).card=T.card := by exact_mod_cast hc
  have hss : (S.card:ℝ)+1=Fintype.card V := by exact_mod_cast hs
  norm_num at h
  have h' : (T.card:ℝ) ≤ (starAt T i).card * (Fintype.card V:ℝ) := by nlinarith [h]
  exact_mod_cast h'

private lemma bad_outside (T : Finset (Finset V)) (S : Finset V) (i : V) (hl : Linear T) :
    (T.filter (fun t ↦ i∈t ∧ ∃ j∈t, j≠i ∧ j∉S)).card ≤ Fintype.card V - S.card := by
  classical
  let B := T.filter (fun t ↦ i∈t ∧ ∃ j∈t,j≠i ∧ j∉S)
  have ex (t : B) := (mem_filter.mp t.2).2.2
  let f (t : B) : V := Classical.choose (ex t)
  have hf (t : B) : f t∈(t:Finset V) ∧ f t≠i ∧ f t∉S := Classical.choose_spec (ex t)
  have hin : Function.Injective f := by
    intro t e h
    by_contra! hn
    have he := hl (mem_filter.mp t.2).1 (mem_filter.mp e.2).1 (Subtype.val_injective.ne hn)
    exact (hf t).2.1 (he (show f t∈((t.val:Set V)∩e.val) from ⟨(hf t).1,h ▸ (hf e).1⟩)
      ⟨(mem_filter.mp t.2).2.1,(mem_filter.mp e.2).2.1⟩)
  have hh := Fintype.card_le_of_injective (fun t : B ↦ (⟨f t,(hf t).2.2⟩ : {j // j∉S}))
    (fun _ _ h ↦ hin (congrArg Subtype.val h))
  simpa only [Fintype.card_coe,Fintype.card_subtype_compl] using hh

private lemma two_extenders (T : Finset (Finset V)) (S : Finset V) (i : V) (hl : Linear T)
    (hg : Fintype.card V - S.card + 1 < (starAt T i).card) :
    ∃ e∈T,∃ t∈T,e≠t ∧ (i∈e ∧ ∀ j∈e,j≠i → j∈S) ∧ (i∈t ∧ ∀ j∈t,j≠i → j∈S) := by
  classical
  let B := T.filter fun t ↦ i∈t ∧ ∃ j∈t,j≠i ∧ j∉S
  let A := starAt T i \ B
  have hb : B.card ≤ Fintype.card V - S.card := bad_outside T S i hl
  have hc : (starAt T i).card ≤ A.card + B.card := card_le_card_sdiff_add_card ..
  have h : 1 < A.card := by omega
  have hA (t : Finset V) (ht : t∈A) : t∈T ∧ i∈t ∧ ∀j∈t,j≠i → j∈S := by
    obtain ⟨he,hh⟩ := mem_sdiff.mp ht
    obtain ⟨ht,hi⟩ := mem_filter.mp he
    refine ⟨ht,hi,fun j hj hn ↦ ?_⟩
    by_contra hh'; exact hh (mem_filter.mpr ⟨ht,hi,j,hj,hn,hh'⟩)
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp h
  exact ⟨a,(hA a ha).1,b,(hA b hb).1,hab,(hA a ha).2,(hA b hb).2⟩

private lemma enlarge_to_all {K : Type*} [Field K] {H : DegreeHeight K} {x : V → Pt K} {Γ : Set K}
    (T : Finset (Finset V)) (q : Finset V → Pt K) (hl : Linear T)
    (hw : Function.Injective (fun v ↦ (x v).2)) (hqw : Set.InjOn (fun e ↦ (q e).2) T)
    (h3 : ∀ t∈T,t.card=3) (hu : ∀ t∈T,∀i∈t,unit (x i) (q t)) (S : Finset V) {R : ℝ}
    (h : Charted H x Γ R S) (hd : ∀i, Fintype.card V - S.card + 1 < (starAt T i).card) :
    Charted H x Γ (81*R) univ := by
  classical
  obtain ⟨p,g,hg,h0,hr⟩ := h
  refine ⟨p,g,hg,h0,fun i _ ↦ ?_⟩
  obtain ⟨e,he,t,ht,hne,he',ht'⟩ := two_extenders T S i hl (hd i)
  have hh (u : Finset V) (hh : u∈T) (ht : i∈u ∧ ∀j∈u,j≠i → j∈S) :
      gaugeDist H g p (q u) ≤ 9*R := by
    have h2 := card_erase_add_one ht.1
    rw [h3 u hh] at h2
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (by omega : 1<(u.erase i).card)
    obtain ⟨hai,hau⟩ := mem_erase.mp ha
    obtain ⟨hbi,hbu⟩ := mem_erase.mp hb
    have hbound := center_bound H h0 (hu u hh a hau) (hu u hh b hbu) (hw.ne hab)
    have hx := dist_triangle H g (x a) p (x b)
    rw [dist_symm H g (x a) p] at hx
    linarith [dist_triangle H g p (x a) (q u),hr a (ht.2 a hau hai),hr b (ht.2 b hbu hbi)]
  have hbound := center_bound H h0 (unit_symm (hu e he i he'.1)) (unit_symm (hu t ht i ht'.1))
    (fun h ↦ hne (hqw he ht h))
  have hc := dist_triangle H g (q e) p (q t)
  rw [dist_symm H g (q e) p] at hc
  linarith [dist_triangle H g p (q e) (x i),hh e he he',hh t ht ht']

private lemma large_chart (T L J : Finset (Finset V)) (hp : Pocket T)
    (hn : 0<Fintype.card V) (hT : 0<T.card) {a : ℝ} (ha : 0<a) (ha' : a≤1)
    (hMiss : (T.card:ℝ) - L.card ≤ (a/4)*T.card)
    (hSlack : (∑B∈J,(B.card:ℝ)) ≤ (Fintype.card V:ℝ)*(1+a/4))
    (hL : L ⊆ T) (hcov : ∀ t∈L,∃B∈J,t⊆B) : ∃B∈J,
      (Fintype.card V:ℝ) - B.card < 2*a*Fintype.card V := by
  classical
  have hn' : 0 < (Fintype.card V:ℝ) := by exact_mod_cast hn
  have hT' : 0 < (T.card:ℝ) := by exact_mod_cast hT
  have hsc : L.card ≤ ∑ B∈J,(contained T B).card := by
    apply le_trans (card_le_card ?_) card_biUnion_le
    intro t ht
    obtain ⟨B,hB,h⟩ := hcov t ht
    exact mem_biUnion.mpr ⟨B,hB,mem_filter.mpr ⟨hL ht,h⟩⟩
  by_contra! hh
  have hbo (B : Finset V) (hB : B∈J) : (B.card:ℝ) ≤ (Fintype.card V:ℝ)*(1-a)^2 := by
    nlinarith [hh B hB,mul_nonneg hn'.le (sq_nonneg a)]
  have h := sum_le_sum (s:=J) (fun B h ↦ pocket_linear T hp B (by linarith : 0≤1-a) (hbo B h) hn)
  rw [←sum_mul,←mul_sum] at h
  have hsc' : (L.card:ℝ) ≤ ∑ B∈J,((contained T B).card:ℝ) := by exact_mod_cast hsc
  have h1 := mul_le_mul_of_nonneg_right hsc' hn'.le
  have h2 := mul_le_mul_of_nonneg_left hSlack (show 0≤(1-a)*(T.card:ℝ) by positivity)
  have hl : (L.card:ℝ) ≤ (1-a)*(1+a/4)*T.card := by
    apply le_of_mul_le_mul_right _ hn'
    calc
      _ ≤ _ := h1.trans (h.trans h2)
      _ = (1-a)*(1+a/4)*T.card*(Fintype.card V:ℝ) := by ring
  nlinarith [mul_pos ha hT',mul_nonneg (sq_nonneg a) hT'.le]

private lemma markov_bad (T : Finset (Finset V)) (f : Finset V → ℝ) {E k : ℝ}
    (hk : 0<k) (he : 0≤E) (hf : ∀t∈T,0≤f t) (hM : ∑t∈T,f t ≤ T.card*E) :
    ((T.filter (fun t ↦ k*E < f t)).card:ℝ)*k ≤ T.card := by
  classical
  let S := T.filter (fun t ↦ k*E < f t)
  by_contra! h
  have hne : S.Nonempty := by
    by_contra! hn
    have hz : S.card = 0 := by simp [hn]
    change (T.card:ℝ) < (S.card:ℝ)*k at h
    simp [hz] at h
    exact (Nat.cast_nonneg _).not_gt h
  have hh := sum_lt_sum_of_nonempty hne (fun s h ↦ (mem_filter.mp h).2 : ∀ s∈S,k*E<f s)
  simp only [sum_const,nsmul_eq_mul] at hh
  have hu := sum_le_sum_of_subset_of_nonneg (filter_subset (fun t ↦ k*E<f t) T) (fun t ht _ ↦ hf t ht)
  exact (mul_le_mul_of_nonneg_right (le_of_lt h) he).not_gt (by simpa [mul_assoc] using hh.trans_le (hu.trans hM))

/-- Sum of the squared-chord heights over all (ordered) site pairs of an edge. -/
noncomputable def edgeHeight {K : Type*} [Field K] (H : DegreeHeight K) (x : V→Pt K) (t : Finset V) :=
  ∑ i∈t,∑j∈t,H.h (chord (x i) (x j))

lemma edgeHeight_nonneg {K : Type*} [Field K] (H : DegreeHeight K) (x : V→Pt K) (t : Finset V) :
    0≤edgeHeight H x t := sum_nonneg (fun _ _ ↦ sum_nonneg fun _ _ ↦ H.nonneg _)

lemma chord_le_height {K : Type*} [Field K] (H : DegreeHeight K) (x : V→Pt K) {t : Finset V}
    {i j : V} (hi : i∈t) (hj : j∈t) : H.h (chord (x i) (x j)) ≤ edgeHeight H x t :=
  (single_le_sum (fun a _ ↦ H.nonneg (chord (x i) (x a))) hj).trans
    (single_le_sum (fun a _ ↦ sum_nonneg (fun b _ ↦ H.nonneg (chord (x a) (x b)))) hi)

/-- A dense pocket-critical co-unit configuration, in split coordinates. After translating
and rotating by a single allowed frame, **all** its sites have height bounded uniformly
by the mean height of the squared chords on its marked triangles. -/
theorem robust_normalize (d : ℕ) (hd : 0<d) : ∃ N : ℕ, ∃ C : ℝ,
    ∀ {K V : Type*} [Field K] [Fintype V] [DecidableEq V] (H : DegreeHeight K) (x : V → Pt K)
    (Γ : Set K) (T : Finset (Finset V)) (q : Finset V → Pt K) {E : ℝ},
    N ≤ Fintype.card V → Fintype.card V ^ 2 ≤ d*T.card → Pocket T → Linear T →
    Function.Injective (fun i ↦ (x i).1) → Function.Injective (fun i ↦ (x i).2) →
    Set.InjOn (fun t ↦ (q t).2) T → (∀t∈T,t.card=3) →
    (∀t∈T,∀i∈t,unit (x i) (q t) ∧ (x i).1-(q t).1∈Γ) →
    0≤E → (∑t∈T,edgeHeight H x t) ≤ T.card*E → Charted H x Γ (C*E) univ := by
  classical
  let a : ℝ := 1/(8*d)
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have ha : 0<a := by dsimp [a]; positivity
  have hda : a*(d:ℝ)=1/8 := by dsimp [a]; field_simp
  let γ : ℝ := a / (8*d)
  have hγ : 0<γ := by dsimp [γ]; positivity
  obtain ⟨A,hA,hcover⟩ := chart_cover γ hγ
  let Z := 4*(A:ℝ)^2/a + 4*d
  let N := A*(A+1)^2 + ⌈Z⌉₊ + 1
  refine ⟨N,81*11^(A+1)*14*(8/a),?_⟩
  intro K V _ _ _ H x Γ T q E hn hden hp hl hz hw hqw h3 hu he htot
  let n : ℝ := Fintype.card V
  have hn' : A*(A+1)^2 < Fintype.card V := by dsimp [N] at hn; omega
  have hn0 : 0<Fintype.card V := Nat.zero_lt_of_lt hn'
  have hnp : 0<n := by dsimp [n]; exact_mod_cast hn0
  have hm : n^2 ≤ (d:ℝ)*T.card := by dsimp [n]; exact_mod_cast hden
  have hT : 0<T.card := by
    by_contra! he'
    simp only [Nat.le_zero.mp he',mul_zero] at hden
    have hhh := Nat.pow_pos hn0 (n:=2)
    omega
  have hzn : Z ≤ n := by
    apply (Nat.le_ceil Z).trans
    dsimp [n]; exact_mod_cast (show ⌈Z⌉₊ ≤ Fintype.card V by dsimp [N] at hn; omega)
  have hnd : 4*(d:ℝ) ≤ n := le_trans (le_add_of_nonneg_left (by positivity)) hzn
  have han : 4*(A:ℝ)^2 ≤ n*a := by
    apply (div_le_iff₀ ha).mp
    exact le_trans (le_add_of_nonneg_right (by positivity)) hzn
  let f := edgeHeight H x
  let R := (8/a)*E
  let G := T.filter (fun t ↦ f t ≤ R)
  have hG : G⊆T := filter_subset ..
  obtain ⟨L,hL,hsmall,J,hJ,hdJ,hcov,hchart⟩ := hcover H x Γ G q (by positivity : 0≤R) hz hw hn'
      (fun t ht ↦ h3 t (hG ht)) (hl.mono hG) (fun t ht ↦ hu t (hG ht))
      (fun t ht i hi j hj _ ↦ (chord_le_height H x hi hj).trans (mem_filter.mp ht).2)
  have hgl := card_sdiff_add_card_eq_card hL
  have hi : ((G\L).card:ℝ) + L.card = G.card := by exact_mod_cast hgl
  have heq : T\G = T.filter (fun t ↦ R<f t) := by ext t; simp [G,Finset.mem_sdiff]; tauto
  have hh := markov_bad T f (by positivity : 0<8/a) he (fun t _ ↦ edgeHeight_nonneg H x t) htot
  change ((T.filter (fun t ↦ R < f t)).card:ℝ) * (8/a) ≤ _ at hh
  rw [←heq] at hh
  have hmg : ((T\G).card:ℝ) ≤ a/8*T.card := by
    have := mul_le_mul_of_nonneg_right hh ha.le
    field_simp [ha.ne'] at this
    linarith
  have hgt : ((T\G).card:ℝ) + G.card = T.card := by exact_mod_cast card_sdiff_add_card_eq_card hG
  have hLg : ((G\L).card:ℝ) ≤ a/8*T.card := by
    apply hsmall.trans
    change γ*n^2 ≤ _
    have h := mul_le_mul_of_nonneg_left hm hγ.le
    calc
      _ ≤ _ := h
      _ = a/8*T.card := by dsimp [γ]; field_simp
  have hMiss : (T.card:ℝ)-L.card ≤ a/4*T.card := by linarith
  have hSlack : (∑B∈J,(B.card:ℝ)) ≤ n*(1+a/4) := by
    have h : (∑B∈J,(B.card:ℝ)) ≤ n+(J.card:ℝ)^2 := by dsimp [n]; exact_mod_cast packing_sum J hdJ
    have h' : (J.card:ℝ)^2 ≤ (A:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hJ 2
    linarith
  have ha' : a≤1 := by
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    dsimp [a]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  obtain ⟨B,hB,hSmall⟩ := large_chart T L J hp hn0 hT ha ha' hMiss hSlack (hL.trans hG) hcov
  have dh (i:V) : Fintype.card V - B.card + 1 < (starAt T i).card := by
    have hg : (T.card:ℝ) ≤ (starAt T i).card*n := by dsimp [n]; exact_mod_cast pocket_degree T hp i
    have hdg := hm.trans (mul_le_mul_of_nonneg_left hg hd'.le)
    have hdeg : n ≤ (d:ℝ)*(starAt T i).card := by
      apply le_of_mul_le_mul_right _ hnp
      nlinarith only [hdg]
    change n - B.card < 2*a*n at hSmall
    have hdS := mul_lt_mul_of_pos_right hSmall hd'
    have hdn := congrArg (· * n) hda
    have hdiff : 4*((Fintype.card V-B.card:ℕ):ℝ)*d < n := by
      rw [Nat.cast_sub (card_le_univ _)]
      change 4*(n-B.card)*d<n
      nlinarith only [hdS,hdn]
    have hi : ((Fintype.card V-B.card:ℕ):ℝ)+1 < (starAt T i).card := by
      apply lt_of_mul_lt_mul_left (a:=(d:ℝ)) _ hd'.le
      nlinarith only [hnd,hdeg,hdiff,hnp]
    exact_mod_cast hi
  refine (enlarge_to_all T q hl hw hqw h3 (fun t ht i hi ↦ (hu t ht i hi).1) B (hchart B hB) dh).mono
    Subset.rfl (by dsimp [R]; ring_nf; rfl)

end Erdos104.HeightFrame
