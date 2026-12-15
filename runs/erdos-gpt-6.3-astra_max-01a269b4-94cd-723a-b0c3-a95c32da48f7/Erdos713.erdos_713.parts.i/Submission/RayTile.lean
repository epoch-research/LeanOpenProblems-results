import Submission.Canvas

/-! Under the arrow rank hypotheses, four rays with distinct endpoints, a
common center and full rank on the input side form a free tile of length one.
Such tiles are ruled out in the pattern by `Locked`. -/
namespace EP713
open Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {d : Finset V → ℝ} {L M : V}

-- Use the initial port for `none`, and the end of a letter for each other joint.
private lemma port_covers (j : Joint) : ∃ s b o, port s b o = j := by
  rcases j with _ | ⟨w,i,k⟩
  · exact ⟨(0,0), false, (false,false), rfl⟩
  have loc : ∀ w : Bool, ∀ i : Fin 5, ∃ a b, location a b = (w,i) := by decide +kernel
  have off : ∀ k : Fin 6, ∃ p q, offset p q = k := by decide +kernel
  obtain ⟨a,b,h⟩ := loc w i
  obtain ⟨p,q,e⟩ := off k
  refine ⟨(a,p), !(decide (k.val % 2 = 1)), (b,q), ?_⟩
  simp [port, e, h]

private lemma off_carriers (D : IsDim d) (hz : d {L,M} = 0) {x : V} (hx : 0 < d {x}) :
    x ≠ L ∧ x ≠ M := by
  have hn : x ∉ ({L,M} : Finset V) := fun h =>
    hx.not_ge ((D.mono (singleton_subset_iff.mpr h)).trans hz.le)
  simpa using hn

private lemma diff_rank {x y : V} (hx : d {x} = 1) (hy : d {y} = 2) : x ≠ y := by
  rintro rfl
  linarith only [hx,hy]

private lemma reverse_data {x y c t : V} (h : RayData d x c y t) : RayData d y c x t := by
  refine ⟨⟨h.dy,h.dc,h.dx,?_,h.dyc,h.dxc,?_⟩,?_⟩
  · dcalc [h.dxy]
  · dcalc [h.rank]
  · dcalc [h.dtxy]

-- In the presence of the center, either endpoint determines the other.
private lemma switch_end {x c y : V} (D : IsDim d) (h : ArrowData d x c y) (A : Finset V) :
    d (insert x (insert c A)) = d (insert y (insert c A)) := by
  dcalc [D.sm {x} A {y,c}, D.sm {y} A {x,c}, D.up ({x,c} ∪ A) {y}, D.up ({y,c} ∪ A) {x},
    h.rank, h.dxc, h.dyc]

section
variable {u v t : Occ → V} {c : V}

private lemma switch_bank (D : IsDim d) (h : ∀ o, ArrowData d (u o) c (v o)) :
    d (insert c (bank u)) = d (insert c (bank v)) := by
  have aux (S : Finset Occ) (A : Finset V) :
      d (insert c (S.image u ∪ A)) = d (insert c (S.image v ∪ A)) := by
    induction S using Finset.induction_on generalizing A with
    | empty => simp
    | insert i S _ ih =>
      rw [image_insert, image_insert]
      dcalc [switch_end D (h i) (S.image u ∪ A), ih (insert (v i) A)]
  simpa only [bank, union_empty] using aux univ ∅

/-- Any two inputs with the center have rank at least four. If the two rays
used the same transversal, that transversal and the center (rank three)
would determine both inputs. -/
private lemma transversal_inj (D : IsDim d)
    (rays : ∀ o, Ray G d L M (u o) c (v o) (t o))
    (h : ∀ o, RayData d (u o) c (v o) (t o))
    (full : d (insert c (bank u)) = 6) : Function.Injective t := by
  intro i j e
  by_contra ne
  have low : 4 ≤ d {u i,u j,c} := by
    have rest : ∀ i j : Occ, i ≠ j → ∃ k l : Occ, univ = {i,j,k,l} := by decide +kernel
    obtain ⟨k,l,he⟩ := rest i j ne
    rw [bank, he] at full
    dcalc [full, D.add1 (u k) {u l,u i,u j,c}, D.add1 (u l) {u i,u j,c}, (h k).dx, (h l).dx]
  have hi := (h i).dtxy
  rw [e] at hi
  dcalc [low, D.up {u i,u j,c} {t j,v i,v j}, D.sm {u i,v i} {u j,v j,c} {t j},
    D.sm {u j,v j} {c} {t j}, hi, (h j).dtxy, (rays j).dt, (rays j).dtc]

private lemma bank_cap (D : IsDim d) (hu : ∀ i, d {u i} = 1) : d (bank u) ≤ 4 := by
  rw [bank_four]
  linarith only [D.add1 (u (false,false)) {u (false,true),u (true,false),u (true,true)},
    D.add1 (u (false,true)) {u (true,false),u (true,true)}, D.add1 (u (true,false)) {u (true,true)},
    hu (false,false), hu (false,true), hu (true,false), hu (true,true)]

private lemma ray_rise (D : IsDim d) (hz : d {L,M} = 0)
    (h : ∀ o, RayData d (u o) c (v o) (t o)) (hd : ∀ o, d {t o} = 2)
    (full : d (insert c (bank u)) = 6) (w : V)
    (hw : w ∈ bank v ∨ w = c ∨ ∃ o, t o = w) :
    let A := insert L (insert M (bank u))
    d A < d (insert w A) := by
  suffices d (bank u) < d (insert w (bank u)) by
    dcalc [this, D.null_union hz (bank u), D.null_union hz (insert w (bank u))]
  have cap := bank_cap D (u := u) (fun i => (h i).dx)
  -- With both endpoints known, adding the center costs at most one.
  -- Hence the opposite endpoint must already raise the bank rank to five.
  have gain (i : Occ) : 5 ≤ d (insert (v i) (bank u)) := by
    have hu : u i ∈ bank u := mem_image_of_mem u (mem_univ i)
    have hs : {u i,v i} ⊆ insert (v i) (bank u) :=
      insert_subset_iff.mpr ⟨mem_insert_of_mem hu, singleton_subset_iff.mpr (mem_insert_self ..)⟩
    dcalc [D.dr1 c hs, D.mono (insert_subset_insert c (subset_insert (v i) (bank u))),
      full, (h i).rank, (h i).dxy]
  rcases hw with hw | rfl | ⟨i,rfl⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    linarith only [cap, gain i]
  · linarith only [cap, full]
  -- The transversal determines that endpoint, so it also increases rank.
  · dcalc [cap, gain i, D.up (insert (v i) (bank u)) {u i,t i},
      D.sm {u i,v i} (bank u) {t i}, (h i).dtxy, hd i]

private def ray_tile (u v t : Occ → V) (c : V) : Tile V where
  p i := if i = 0 then u else v
  t _ := t
  c _ := c

private lemma rays_valid (D : IsDim d) (hz : d {L,M} = 0)
    (rays : ∀ o, Ray G d L M (u o) c (v o) (t o))
    (h : ∀ o, RayData d (u o) c (v o) (t o))
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ o r, u o ≠ v r)
    (ht : Function.Injective t) : (ray_tile u v t c).Valid G L M 1 := by
  have dc := (h (false,false)).dc
  have dp (i : ℕ) (o : Occ) : d {(ray_tile u v t c).p i o} = 1 := by
    by_cases hi : i = 0
    · subst i; exact (h o).dx
    · simp only [ray_tile, if_neg hi, (h o).dy]
  refine {
    on_car := ?_
    left := ?_
    right := ?_
    center := fun _ _ o => (rays o).tc
    pp := ?_
    tt := fun _ _ hi hj _ _ e => ⟨by omega, ht e⟩
    cc := fun _ _ hi hj _ => by omega
    pt := fun i _ _ _ o r => diff_rank (dp i o) (rays r).dt
    pc := fun i _ _ _ o => diff_rank (dp i o) dc
    tc := fun _ _ _ _ o => (rays o).tc.ne
    p_car := fun i _ o => off_carriers D hz (by rw [dp]; norm_num)
    t_car := fun _ _ o => off_carriers D hz (by norm_num [ray_tile, (rays o).dt])
    c_car := fun _ _ => off_carriers D hz (by norm_num [ray_tile, dc]) }
  · intro i hi o
    interval_cases i
    · exact (rays o).onL
    · exact (rays o).onM
  · intro i hi o
    obtain rfl := Nat.lt_one_iff.mp hi
    exact (rays o).tx
  · intro i hi o
    obtain rfl := Nat.lt_one_iff.mp hi
    exact (rays o).ty
  · intro i j hi hj o r e
    interval_cases i <;> interval_cases j
    · exact ⟨rfl, hu e⟩
    · exact (huv o r e).elim
    · exact (huv r o e.symm).elim
    · exact ⟨rfl, hv e⟩

private lemma rays_free (D : IsDim d) (hz : d {L,M} = 0)
    (rays : ∀ o, Ray G d L M (u o) c (v o) (t o))
    (h : ∀ o, RayData d (u o) c (v o) (t o))
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ o r, u o ≠ v r)
    (full : d (insert c (bank u)) = 6) : FreeTile G d L M 1 u v := by
  have ht := transversal_inj D rays h full
  refine ⟨ray_tile u v t c, rays_valid D hz rays h hu hv huv ht, rfl, rfl, ?_⟩
  intro b w hw
  have tag : w ∈ bank ((ray_tile u v t c).side 1 (!b)) ∨ w = c ∨ ∃ o, t o = w := by
    rw [Tile.tags, mem_union, Tile.mem_core] at hw
    rcases hw with hw | (⟨i,_,e⟩ | ⟨i,o,_,e⟩ | ⟨i,o,hi,hk,_⟩)
    · exact .inl hw
    · exact .inr (.inl e.symm)
    · exact .inr (.inr ⟨o,e⟩)
    · omega
  have dt (i : Occ) := (rays i).dt
  -- Reverse only the rank data: no reverse incidence hypothesis is needed.
  cases b
  · exact ray_rise D hz h dt full w tag
  · have full' := (switch_bank D (fun o => (h o).toArrowData)).symm.trans full
    exact ray_rise D hz (fun o => reverse_data (h o)) dt full' w tag

end

theorem draw_blocked (R : Room G d) (hz : d {L,M} = 0) (hne : L ≠ M)
    (data : ∀ {x c y t}, Ray G d L M x c y t → RayData d x c y t) :
    Blocked (Draw G d L M) d := by
  intro x y c hx hy hxy draws full
  have joint (j : Joint) : G.Adj L (x j) ∧ d {x j} = 1 := by
    obtain ⟨s,b,o,rfl⟩ := port_covers j
    obtain ⟨t,ht⟩ := draws s b o
    exact ⟨ht.onL, (data ht).dx⟩
  refine R.locked 1 (by decide) L M hne x y hx hy hxy ?_ (fun j => (joint j).1) ?_
  · intro j
    exact off_carriers R.toIsDim hz (by rw [(joint j).2]; norm_num)
  intro s b
  have rays : ∀ o, ∃ t, Ray G d L M (x (port s b o)) (c s b) (y s o) t := draws s b
  choose t ht using rays
  refine rays_free R.toIsDim hz ht (fun o => data (ht o)) ?_ ?_ (fun o => hxy _ s) (full s b)
  · intro o r h
    have e : (b,o) = (b,r) := port_injective s (hx h)
    exact congrArg Prod.snd e
  · intro o r h
    have e : (s,o) = (s,r) := hy h
    exact congrArg Prod.snd e

end EP713
