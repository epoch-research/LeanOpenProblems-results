import Submission.FrameLower713Geometry

/-!
# Many good quadrangles in a C₄-free, J-free graph

`goodCount_lower` is the finite counting/forcing estimate of §2.1 for genuinely
linear graphs.  It uses the ordered missing-pair count from `DesignTrim713` and
the actual (witness-forgetting) `QuadrangleLatin713.goodCount`. Only XY and YZ
are requested: if both joins exist and are different, the completed diagram
is a copy of `Fano713.J` unless a point label collides with a line label.
The latter coincidences are counted in the *original graph*, not its double cover.
-/

noncomputable section
namespace FrameLower713
open Finset Function Fano713.Label QuadrangleLatin713 DesignTrim713
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A chosen common neighbor when one exists; the fallback is never used as
a valid join/meet. In particular no nonemptiness hypothesis on `V` is needed. -/
private def pick (a b : V) : V :=
  if h : ∃ z, G.Adj a z ∧ G.Adj b z then h.choose else a

private lemma pick_spec {a b : V} (h : (a,b) ∉ missingPairs G) :
    G.Adj a (pick G a b) ∧ G.Adj b (pick G a b) := by
  have he : ∃ z, G.Adj a z ∧ G.Adj b z := by
    by_contra h'; exact h ((mem_missingPairs G).mpr (.inr h'))
  simpa only [pick, dif_pos he] using he.choose_spec

/-- A total bookkeeping assignment. Failed steps are charged to missing pairs. -/
private def completion (f : Frame V) : Lab → V :=
  let a := f 0; let b := f 1; let c := f 2; let d := f 3
  let ab := pick G a b; let ac := pick G a c; let ad := pick G a d
  let bc := pick G b c; let bd := pick G b d; let cd := pick G c d
  let x := pick G ab cd; let y := pick G ac bd; let z := pick G ad bc
  ![a,b,c,d,x,y,z,ab,ac,ad,bc,bd,cd,pick G x y,pick G y z]

private lemma completion_corner (f : Frame V) (i : Fin 4) : completion G f (cornerLabel i) = f i := by
  fin_cases i <;> rfl

private lemma completion_rule (f : Frame V) (i : Lab) (hi : 0 < layer i) :
    completion G f i = pick G (completion G f (inputs i).1) (completion G f (inputs i).2) := by
  fin_cases i <;> first | rfl | exact False.elim ((by decide : ¬ _) hi)

private def MissingAt (L : Lab → V) (i : Lab) := (L (inputs i).1, L (inputs i).2) ∈ missingPairs G

private theorem completion_edges (f : Frame V) (u : ℕ)
    (h : ∀ t, 0 < layer t → layer t ≤ u → ¬ MissingAt G (completion G f) t) :
    HasEdges G (completion G f) u := by
  have hf (i j : Lab) (he : Feeds u i j) : G.Adj (completion G f i) (completion G f j) := by
    obtain ⟨hj,hju,hp⟩ := he
    have hh := pick_spec G (h j hj hju)
    rw [completion_rule G f j hj]
    rcases hp with rfl | rfl
    · exact hh.1
    · exact hh.2
  intro i j hi; exact hi.elim (hf i j) (fun e => (hf j i e).symm)

/-- At least one of the reconstruction programs applies (witness labels need
not be unique). -/
def Exceptional (f : Frame V) : Prop := ∃ r ∈ recipes, Admits G r.2 f

variable {G}

private lemma exceptional_of_fault {t : Fault} (ht : t ∈ recipes.map Prod.fst) {f : Frame V}
    {L : Lab → V} (hf : ∀ i, L (cornerLabel i) = f i) (h : t.Holds G L) : Exceptional G f := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  exact ⟨r,hr,L,hf,fun c hc => h.cmd ((recipes_valid r hr).2 c hc)⟩

private lemma exceptional_of_triple {f : Frame V} {L : Lab → V}
    (hf : ∀ i, L (cornerLabel i) = f i) (h : HasTriple G L) : Exceptional G f := by
  obtain ⟨k,hk,v,hv⟩ := h
  let L' (i : Lab) := if i = XY then v else L i
  have hfix (i : Lab) (hi : i.val < 4) : L' i = L i := if_neg (by rintro rfl; contradiction)
  apply exceptional_of_fault (recipes_collinear k hk) (L := L')
  · intro i; rw [hfix _ i.isLt]; exact hf i
  · refine ⟨?_,fun _ _ h => False.elim h,trivial⟩
    intro i j hij
    obtain ⟨rfl,hj,hjk⟩ := hij
    rw [hfix j hj]; simpa only [L', if_pos rfl] using hv j hj hjk

private lemma only_one_last_below {s t : Lab} (hs : layer s = 3) (ht : layer t = 3)
    (hs' : s.val < 14) (ht' : t.val < 14) : s = t := by decide +revert

private lemma last_pair {i j : Lab} (hi : layer i = 3) (hj : layer j = 3) (hij : i ≠ j) :
    (i = XY ∧ j = YZ) ∨ (i = YZ ∧ j = XY) := by decide +revert

omit [Fintype V] in
/-- OR-forcing on a fully resolved noncollinear frame: equality of the final
lines gives a good frame, and in the other case `J.Free` forces a nonincident
point/line label collision. -/
theorem good_or_clash (hl : Linear G) (hj : Fano713.J.Free G) {f : Frame V} {L : Lab → V}
    (hf : ∀ i, L (cornerLabel i) = f i) (he : HasEdges G L 3) (hn : ¬ HasTriple G L) :
    GoodFrame G f ∨ ∃ p l : Lab, p.val < 7 ∧ 7 ≤ l.val ∧ ¬ Edge 3 p l ∧ L p = L l := by
  have hom {i j : Lab} (e : Fano713.J.Adj i j) : G.Adj (L i) (L j) :=
    he i j ((edge_three_iff_J i j).mpr e)
  have hp := pointsApart_of_noTriple hl he hn
  have ls := @lines_ne_except_last _ G L hl he hn
  by_cases hk : L XY = L YZ
  · left
    refine ⟨L,hf,hom,hk,?_,?_⟩
    · intro i j eq; by_contra hij
      apply hp (pointLabel i) (pointLabel j) i.isLt j.isLt _ eq
      exact fun e => hij (Fin.ext (congrArg (fun a : Lab => a.val) e))
    · intro i j eq; by_contra hij
      have hst : lineLabel i ≠ lineLabel j := by
        intro h'; apply hij; apply Fin.ext
        have ev := congrArg Fin.val h'
        change 7 + i.val = 7 + j.val at ev; omega
      apply ls (s := lineLabel i) (t := lineLabel j) (by dsimp [lineLabel]; omega)
        (by dsimp [lineLabel]; omega) hst _ eq
      intro hi hj'; exact (hst (only_one_last_below hi hj' (by dsimp [lineLabel]; omega)
        (by dsimp [lineLabel]; omega))).elim
  · right
    by_contra hno
    apply hj
    refine ⟨⟨⟨L,hom⟩,?_⟩⟩
    intro i j eq
    change L i = L j at eq
    by_contra hij
    have crossBad {p l : Lab} (hp : p.val < 7) (hl : 7 ≤ l.val) (e : L p = L l) : False :=
      hno ⟨p,l,hp,hl,fun a => (he p l a).ne e,e⟩
    by_cases hi : i.val < 7 <;> by_cases hq : j.val < 7
    · exact hp i j hi hq hij eq
    · exact crossBad hi (by omega) eq
    · exact crossBad hq (by omega) eq.symm
    · apply ls (s := i) (t := j) (by omega) (by omega) hij _ eq
      intro hi hj'
      rcases last_pair hi hj' hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hk
      · exact Ne.symm hk

/-- Every ordered frame is good or counted by an exceptional program. A missing
pair at the *first failing layer* needs only the incidences of earlier layers. -/
theorem good_or_exceptional (hl : Linear G) (hj : Fano713.J.Free G) (f : Frame V) :
    GoodFrame G f ∨ Exceptional G f := by
  let L := completion G f
  have hf (i : Fin 4) : L (cornerLabel i) = f i := completion_corner G f i
  by_cases hn : HasTriple G L
  · exact Or.inr (exceptional_of_triple hf hn)
  let fail (u : ℕ) := ∃ t : Lab, layer t = u ∧ 0 < u ∧ MissingAt G L t
  by_cases hbad : ∃ u, fail u
  · right
    obtain ⟨t,ht,htpos,hm⟩ := Nat.find_spec hbad
    have hp : 0 < layer t := ht ▸ htpos
    have prev : HasEdges G L (layer t - 1) := by
      apply completion_edges
      intro s hs hst hbad'
      have hm' := Nat.find_min' hbad (show fail (layer s) from ⟨s,rfl,hs,hbad'⟩)
      omega
    apply exceptional_of_fault (recipes_missing t hp) hf
    refine ⟨prev,?_,hm⟩
    intro s u hsu
    obtain ⟨h3,hne,hs,hu⟩ := hsu
    exact sidesApart_of_noTriple (prev.mono (by omega)) hn s u hs hu hne
  · have he : HasEdges G L 3 := by
      apply completion_edges
      intro s hs _ hbad'; exact hbad ⟨layer s,s,rfl,hs,hbad'⟩
    rcases good_or_clash hl hj hf he hn with hg | ⟨p,l,hp,hl',hed,eq⟩
    · exact Or.inl hg
    · right
      apply exceptional_of_fault (recipes_clash p l hp hl' hed) hf
      refine ⟨he,?_,eq⟩
      intro i j h
      rcases h with ⟨hne,⟨hi,hj'⟩ | ⟨hi,hj'⟩⟩
      · exact pointsApart_of_noTriple hl he hn i j hi hj' hne
      · exact sidesApart_of_noTriple (he.mono (by decide)) hn i j hi hj' hne

private lemma count_split {P A B : Frame V → Prop} (h : ∀ f, P f → A f ∨ B f) :
    count P ≤ count A + count B := by
  apply le_trans _ (card_union_le (univ.filter A) (univ.filter B))
  apply card_le_card
  intro f hf
  have hp := (mem_filter.mp hf).2
  simpa only [mem_union, mem_filter, mem_univ, true_and] using h f hp

private lemma count_exists_list {α : Type*} (rs : List α) (P : α → Frame V → Prop) :
    count (fun f => ∃ r ∈ rs, P r f) ≤ (rs.map fun r => count (P r)).sum := by
  induction rs with
  | nil => simp [count]
  | cons r rs ih =>
    rw [List.map_cons,List.sum_cons]
    apply le_trans _ (Nat.add_le_add_left ih _)
    apply count_split
    rintro f ⟨q,hq,he⟩
    rcases List.mem_cons.mp hq with rfl | ht
    · exact Or.inl he
    · exact Or.inr ⟨q,ht,he⟩

/-- Finite bound on the exceptional-frame count, without any `J`-free assumption. -/
theorem exceptional_count_le (hl : Linear G) {d : ℕ} (e : PencilNumbering G d) :
    count (Exceptional G) ≤ frameError (Fintype.card V) d (missingCount G) := by
  rw [← recipes_cost]
  apply le_trans (count_exists_list recipes (fun r => Admits G r.2))
  exact List.sum_le_sum (fun r hr => count_admits_le hl e (recipes_valid r hr).1)

/-- **The finite §2.1 lower bound.** For `n=|V|`, `d` a degree cap and `M`
the number of missing ordered pairs including the diagonal, the additive loss is
`6 M n² + 4 n² d³ + 5 M d⁴ + 12 n³ + 20 n d⁴ + 2 n d⁵`. No lower bounds on
`n` or `d`, and no regularity assumptions. The joins and meets in the good-frame
predicate are unique because `hl` holds for all distinct graph labels. -/
theorem goodCount_lower [DecidableRel G.Adj] (hl : Linear G) (hj : Fano713.J.Free G)
    {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) : Fintype.card V ^ 4 ≤
    goodCount G + frameError (Fintype.card V) d (missingCount G) := by
  have hs := count_split (V := V) (P := fun _ => True) (A := GoodFrame G) (B := Exceptional G)
    (fun f _ => good_or_exceptional hl hj f)
  have hc : count (fun _ : Frame V => True) = Fintype.card V ^ 4 := by simp [count, Frame]
  rw [hc] at hs
  exact hs.trans (Nat.add_le_add_left (exceptional_count_le hl (pencilNumbering G hdeg)) _)

/-- Form ready to use with `DesignTrim713.highDensity_trim`. -/
theorem goodCount_lower_of_maxDegree [DecidableRel G.Adj] (hl : Linear G) (hj : Fano713.J.Free G)
    {d : ℕ} (hdeg : G.maxDegree ≤ d) : Fintype.card V ^ 4 ≤
    goodCount G + frameError (Fintype.card V) d (missingCount G) :=
  goodCount_lower hl hj (fun v => (G.degree_le_maxDegree v).trans hdeg)

/-- Using graph-theoretic C₄-freeness instead of the linearity predicate. -/
theorem c4free_goodCount_lower [DecidableRel G.Adj] (h4 : (SimpleGraph.cycleGraph 4).Free G)
    (hj : Fano713.J.Free G) {d : ℕ} (hdeg : G.maxDegree ≤ d) : Fintype.card V ^ 4 ≤
    goodCount G + frameError (Fintype.card V) d (missingCount G) :=
  goodCount_lower_of_maxDegree ((free_cycleGraph_four_iff_linear G).mp h4) hj hdeg

/-- A single universal constant on the five error terms. The `n d⁴` term in
the more precise estimate is absorbed into `n d⁵`, also when `d=0`. -/
theorem frameError_le (n d m : ℕ) : frameError n d m ≤
    22 * (n^3 + n^2*d^3 + m*n^2 + m*d^4 + n*d^5) := by
  have h : d^4 ≤ d^5 := by
    cases d with
    | zero => decide
    | succ d => exact Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 5)
  have hm := Nat.mul_le_mul_left n h
  unfold frameError
  ring_nf at hm ⊢
  omega

/-- The lower bound with the universal constant `22` in factored form. -/
theorem goodCount_lower_compact [DecidableRel G.Adj] (hl : Linear G) (hj : Fano713.J.Free G)
    {d : ℕ} (hd : G.maxDegree ≤ d) : let n := Fintype.card V; let m := missingCount G
    n^4 ≤ goodCount G + 22 * (n^3 + n^2*d^3 + m*n^2 + m*d^4 + n*d^5) :=
  (goodCount_lower_of_maxDegree hl hj hd).trans (Nat.add_le_add_left (frameError_le ..) _)

end FrameLower713
