import Submission.RouteCount
import Submission.RouteWalk
import Submission.RouteShort

/-! # One call to the local router

Lift each link of a within-class codegree word through a fresh common
neighbor. Between successive classes use a clean monochromatic bridge.
The used set stays fixed throughout the construction: it is the final
loop-erased path, not the separate joins and bridges, that gets committed.
-/

namespace EG184.Local

namespace RouteConstruction

variable {t : ℕ} {A S : Finset ℕ} {E : Edges} {C : Classes t A S E}
    {D : Stocks t A S E C} {col : ℕ → Hue}

private lemma ends_mem (w : Word) (hne : w ≠ []) : w.headD 0 ∈ w ∧ w.getLastD 0 ∈ w := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons a tail => exact ⟨.head _, by simpa only [List.getLastD_cons] using List.getLastD_mem_cons (l := tail) (a := a)⟩

/-- `P` admits just the two request ends and clean channel vertices. `T i`
additionally asks for an active terminal in class `i`. Thus every place
where a bridge and a join meet is itself an allowed vertex. -/
private lemma routed_walk (ht : 4 ≤ t) (hSA : S ⊆ A) (hc : ColorsOK C D col)
    (R : Reservoir C D col) {m : ℕ} (via : ClassWords C m) (l : Hue)
    {used : Edges} (hu : used.card ≤ t^1006) {bad : Finset ℕ}
    (hF : (forbidden t A used bad).card ≤ t^48) (P : ℕ → Prop)
    (valid : ∀ {z}, P z → z ∈ A ∧ z ∉ forbidden t A used bad)
    (channel : ∀ {z}, z ∈ A → z ∉ forbidden t A used bad → col z = l → P z)
    {x y : ℕ} (hx : x ∈ S \ C.hubs) (hy : y ∈ S \ C.hubs)
    (htg : D.tag x = D.tag y) (px : P x) (py : P y) :
    Short (net (R.R l \ used) P) x y ((2*m+3)*t^2) := by
  let G := net (R.R l \ used) P
  let T (i z : ℕ) : Prop := z ∈ S \ C.hubs ∧ C.idx z = i ∧ P z
  have join {i u v : ℕ} (tu : T i u) (tv : T i v) : Short G u v (2*m) := by
    obtain ⟨w,hw,hchain⟩ := via u tu.1 v tv.1 (tu.2.1.trans tv.2.1.symm) l _ hF
    have hP (z : ℕ) (hz : z ∈ w) : P z := by
      rcases hw.inside z hz with rfl | rfl | h
      · exact tu.2.2
      · exact tv.2.2
      · obtain ⟨hh,hf⟩ := Finset.mem_sdiff.mp h
        obtain ⟨hh,hl⟩ := Finset.mem_filter.mp hh
        exact channel (hSA (C.hubs_sub hh)) hf ((hc.pre z hh).trans hl)
    have lift : w.IsChain (fun a b => Short G a b 2) := by
      apply hchain.imp_of_mem_imp
      intro a b ha hb hab
      obtain ⟨haA,haf⟩ := valid (hP a ha)
      obtain ⟨hbA,hbf⟩ := valid (hP b hb)
      obtain ⟨z,hz,hzf,hcol,haz,hzb⟩ := common_step ht R l used hF haA hbA hab
        (deg_of_clean haA haf) (deg_of_clean hbA hbf)
      have pz := channel hz hzf hcol
      exact (short_edge (hP a ha) pz haz).trans (short_edge pz (hP b hb) hzb)
    have sh := follow_chain w hw.ne lift
    rw [hw.head, hw.last] at sh
    exact sh.mono (Nat.mul_le_mul_left _ hw.len)
  have bridge {i j : ℕ} (hij : D.link i j) : ∃ u v, T i u ∧ T j v ∧ Short G u v 3 := by
    obtain ⟨w,hw,hclean,he⟩ := clean_bridge ht R l hu hF hij
    obtain ⟨⟨h2,h3⟩,_,hv,_,hh,hl,hi,hj⟩ := (D.ok hij).valid w hw
    have hne : w ≠ [] := by rintro rfl; simp at h2
    have hP (z : ℕ) (hz : z ∈ w) : P z := channel
      (Finset.mem_sdiff.mp (hv (List.mem_toFinset.mpr hz))).1 (hclean z hz).2 (hclean z hz).1
    have lift : w.IsChain (fun a b => Short G a b 1) := (chain_of_edges he).imp_of_mem_imp
      fun a b ha hb hab => short_edge (hP a ha) (hP b hb) hab
    obtain ⟨hwh,hwl⟩ := ends_mem w hne
    exact ⟨_,_,⟨hh,hi,hP _ hwh⟩,⟨hl,hj,hP _ hwl⟩,(follow_chain w hne lift).mono (by simpa using h3)⟩
  obtain ⟨w,hne,hh,hl,hlen,hchain⟩ := D.hops x hx y hy htg
  have sh := follow_hops (T := T) (G := G) join bridge w hne hchain
    (x := x) (y := y) ⟨hx,hh.symm,px⟩ ⟨hy,hl.symm,py⟩
  exact sh.mono (Nat.mul_le_mul_left _ hlen)

/-- Absorb the bridge costs and the one extra vertex in the output word. -/
private lemma word_budget (ht : 16 ≤ t) : (2*(4*t^2+10)+3)*t^2+1 ≤ t^5 := by
  have hk : 23 ≤ t^2 := (show 23 ≤ 16^2 by decide).trans (Nat.pow_le_pow_left ht _)
  have hm : 2*(4*t^2+10)+3 ≤ 9*t^2 := by omega
  have hp : 0 < t^4 := pow_pos (by omega) _
  calc
    _ ≤ (9*t^2)*t^2+1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _
    _ = 9*t^4+1 := by rw [Nat.mul_assoc, ← pow_add]
    _ ≤ 10*t^4 := by omega
    _ ≤ t*t^4 := Nat.mul_le_mul_right _ (by omega)
    _ = t^5 := (pow_succ' t 4).symm

/-- Router from the quantitative within-class word bound. The endpoint
exceptions in `Via.inside` are harmless, even for nonsimple intermediate
words: all vertices are clean and the final word is simple. -/
theorem routes_of_classWords (ht : 16 ≤ t) (hSA : S ⊆ A) (hc : ColorsOK C D col)
    (R : Reservoir C D col) (via : ClassWords C (4*t^2+10)) :
    Routes t A (S \ C.hubs) D.tag col R.R := by
  intro l x y hx hy _ htg _ _ used _ hu hdx hdy bad hb hxb hyb
  let F := forbidden t A used bad
  let P (z : ℕ) : Prop := z ∈ A ∧ z ∉ F ∧ (z = x ∨ z = y ∨ col z = l)
  have ht' : 4 ≤ t := by omega
  have px : P x := ⟨hSA (Finset.mem_sdiff.mp hx).1, end_clean ht' hxb hdx, .inl rfl⟩
  have py : P y := ⟨hSA (Finset.mem_sdiff.mp hy).1, end_clean ht' hyb hdy, .inr (.inl rfl)⟩
  have sh := routed_walk ht' hSA hc R via l hu (forbidden_card ht' hu hb) P
    (fun h => ⟨h.1,h.2.1⟩) (fun hz hf hl => ⟨hz,hf,.inr (.inr hl)⟩) hx hy htg px py
  have nobad (z : ℕ) (hz : P z) : z ∉ bad := fun h => hz.2.1 (Finset.mem_union_left _ h)
  refine finish sh px ?_ nobad (word_budget ht)
  intro z hz
  exact hz.2.2.imp_right (Or.imp_right (fun hl => Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hz.1,hl⟩,nobad z hz⟩))

end RouteConstruction

/-- Local routing in a dense piece. This version works with the original
`t^3` budget in `Classes.via`: the order and terminal-degree hypotheses are
used only to shorten that codegree word. If short words are already part of
the class certificate, `RouteConstruction.routes_of_classWords` needs none
of those density hypotheses. -/
theorem routes_of_reservoir {t : ℕ} (ht : 16 ≤ t) {A S : Finset ℕ} {E : Edges}
    (hhi : A.card ≤ 2*t^1000) (hs : Supported A E) (hSA : S ⊆ A)
    (hd : ∀ v ∈ S, t^999 ≤ degree E v) (C : Classes t A S E) (D : Stocks t A S E C)
    (col : ℕ → Hue) (hc : ColorsOK C D col) (R : Reservoir C D col) :
    Routes t A (S \ C.hubs) D.tag col R.R :=
  RouteConstruction.routes_of_classWords ht hSA hc R (RouteConstruction.classWords_of_indepBound C
    (codegree_independent_card (by omega) hhi hs hd))

/-- The scale threshold is absolute and uniform over pieces and reservoirs. -/
theorem eventually_routes : ∀ᶠ t : ℕ in Filter.atTop,
    ∀ (A S : Finset ℕ) (E : Edges), A.card ≤ 2*t^1000 → Supported A E → S ⊆ A →
      (∀ v ∈ S, t^999 ≤ degree E v) → ∀ (C : Classes t A S E) (D : Stocks t A S E C)
      (col : ℕ → Hue), ColorsOK C D col → ∀ R : Reservoir C D col,
      Routes t A (S \ C.hubs) D.tag col R.R :=
  Filter.eventually_atTop.mpr ⟨16, fun _ ht _ _ _ => routes_of_reservoir ht⟩

end EG184.Local
