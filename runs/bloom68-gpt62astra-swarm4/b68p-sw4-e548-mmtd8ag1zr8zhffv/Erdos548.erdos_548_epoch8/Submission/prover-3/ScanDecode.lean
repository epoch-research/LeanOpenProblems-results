import Submission.ScanBase

/-! # Decoding parent-first scans and tracing a monitored vertex -/

namespace Erdos548.Scan

open List

variable {V W : Type*}

/-- Two cuts at the first letter satisfying `P` agree, including their suffixes. -/
private theorem first_cut_unique {P : W → Prop} {s s' : List W} {a a' : W}
    {t t' : List W} (hs : ∀ z ∈ s, ¬P z) (hs' : ∀ z ∈ s', ¬P z)
    (ha : P a) (ha' : P a') (h : s ++ a :: t = s' ++ a' :: t') :
    s = s' ∧ a = a' ∧ t = t' := by
  induction s generalizing s' with
  | nil =>
    cases s' with
    | nil => exact ⟨rfl, List.cons.inj h⟩
    | cons z zs => exact (hs' z (mem_cons_self ..) ((List.cons.inj h).1 ▸ ha)).elim
  | cons z zs ih =>
    cases s' with
    | nil => exact (hs z (mem_cons_self ..) ((List.cons.inj h).1.symm ▸ ha')).elim
    | cons z' zs' =>
      obtain ⟨rfl, ht⟩ := List.cons.inj h
      obtain ⟨rfl, hrest⟩ := ih (fun u hu => hs u (mem_cons_of_mem _ hu))
        (fun u hu => hs' u (mem_cons_of_mem _ hu)) ht
      exact ⟨rfl, hrest⟩

private theorem decode_segment (G : SimpleGraph W) {es : List (V × V)} {seen : List V}
    {f f' : V → W} {b b' : V → List W} {tail tail' : List W}
    (hv : Valid seen es) (hs : ∀ v ∈ seen, f v = f' v)
    (hf : Follows G es f) (hf' : Follows G es f')
    (hb : Rejects G es f b) (hb' : Rejects G es f' b')
    (hw : segment f b es ++ tail = segment f' b' es ++ tail') :
    (∀ e ∈ es, f e.2 = f' e.2 ∧ b e.2 = b' e.2) ∧ tail = tail' := by
  induction es generalizing seen with
  | nil => exact ⟨by simp, hw⟩
  | cons e es ih =>
    obtain ⟨hp, _, hv⟩ := hv
    have hp' := hs e.1 hp
    have hm : e ∈ e :: es := mem_cons_self ..
    obtain ⟨hblock, hchild, hrest⟩ := first_cut_unique (P := G.Adj (f e.1))
      (hb e hm) (by simpa only [hp'] using hb' e hm)
      (hf e hm) (by simpa only [hp'] using hf' e hm)
      (t := segment f b es ++ tail) (t' := segment f' b' es ++ tail')
      (by simpa [segment, List.append_assoc] using hw)
    have hseen : ∀ v ∈ e.2 :: seen, f v = f' v := by
      intro v hv
      rcases mem_cons.mp hv with rfl | hv
      · exact hchild
      · exact hs _ hv
    obtain ⟨ht, htail⟩ := ih hv hseen
      (fun d hd => hf d (mem_cons_of_mem _ hd)) (fun d hd => hf' d (mem_cons_of_mem _ hd))
      (fun d hd => hb d (mem_cons_of_mem _ hd)) (fun d hd => hb' d (mem_cons_of_mem _ hd)) hrest
    refine ⟨?_, htail⟩
    intro d hd
    rcases mem_cons.mp hd with rfl | hd
    · exact ⟨hchild, hblock⟩
    · exact ht d hd

/-- The word determines every scanned label, its rejection blocks, and the remaining tail. -/
theorem decode {V W : Type*} (G : SimpleGraph W) {r : V} {es : List (V × V)}
    (hv : Valid [r] es) {f f' : V → W} {b b' : V → List W} {tail tail' : List W}
    (hf : Follows G es f) (hf' : Follows G es f')
    (hb : Rejects G es f b) (hb' : Rejects G es f' b')
    (hw : word r es f b tail = word r es f' b' tail') :
    (∀ v ∈ labels r es, f v = f' v) ∧ (∀ e ∈ es, b e.2 = b' e.2) ∧ tail = tail' := by
  obtain ⟨hroot, hseg⟩ := List.cons.inj hw
  obtain ⟨hedges, ht⟩ := decode_segment G hv (by simpa using hroot) hf hf' hb hb' hseg
  refine ⟨?_, fun e he => (hedges e he).2, ht⟩
  intro v h
  rcases mem_cons.mp h with rfl | h
  · exact hroot
  · obtain ⟨e, he, rfl⟩ := mem_map.mp h
    exact (hedges e he).1

/-- On a nodup host word the images of the labels are distinct: they occur in order
as a sublist, even if some blocks are not rejection blocks. -/
theorem injOn_of_word_nodup {r : V} {es : List (V × V)} {f : V → W}
    {b : V → List W} {tail : List W} (hw : (word r es f b tail).Nodup) :
    Set.InjOn f {v | v ∈ labels r es} := by
  have hseg : (es.map Prod.snd).map f <+ segment f b es := by
    clear hw
    induction es with
    | nil => exact .refl _
    | cons e es ih =>
      simpa [segment, List.append_assoc] using
        (sublist_append_of_sublist_right (l₁ := b e.2) (ih.cons_cons (f e.2)))
  have hsub : (labels r es).map f <+ word r es f b tail :=
    (sublist_append_of_sublist_left hseg).cons_cons (f r)
  exact inj_on_of_nodup_map (hw.sublist hsub)

/-- Either the whole list is rejected, or it splits at its first acceptable letter. -/
private theorem cut_or_miss (P : W → Prop) (s : List W) :
    (∀ a ∈ s, ¬P a) ∨ ∃ (q : List W) (z : W) (rem : List W),
      s = q ++ z :: rem ∧ (∀ a ∈ q, ¬P a) ∧ P z := by
  induction s with
  | nil => exact Or.inl (by simp)
  | cons w ws ih =>
    by_cases h : P w
    · exact Or.inr ⟨[], w, ws, rfl, by simp, h⟩
    · rcases ih with hws | ⟨q, z, rem, rfl, hq, hz⟩
      · exact Or.inl (forall_mem_cons.mpr ⟨h, hws⟩)
      · exact Or.inr ⟨w :: q, z, rem, rfl, forall_mem_cons.mpr ⟨h, hq⟩, hz⟩

/-- Extend both tables at a new child without changing any earlier assignment. -/
private theorem assign_fresh {seen : List V} {v : V} (hv : v ∉ seen) (f : V → W)
    (b : V → List W) (z : W) (q : List W) : ∃ (g : V → W) (c : V → List W),
      (∀ u ∈ seen, g u = f u ∧ c u = b u) ∧ g v = z ∧ c v = q := by
  classical
  refine ⟨Function.update f v z, Function.update b v q, ?_, by simp, by simp⟩
  intro u hu
  have hne : u ≠ v := fun he => hv (he ▸ hu)
  simp [Function.update_of_ne hne]

/-- Consume only `pre`, keeping `x` in reserve. If there is no next match, use `x`
for the blocked child; if `es` runs out, use `x` for the reserved last edge. The
latter edge's block need not consist of rejections. -/
private theorem scan_before (G : SimpleGraph W) {last : V × V} (x : W)
    {es : List (V × V)} {seen : List V} (hv : Valid seen (es ++ [last]))
    (f : V → W) (b : V → List W) (pre : List W) :
    ∃ (as : List (V × V)) (d : V × V) (g : V → W) (c : V → List W),
      (∀ u ∈ seen, g u = f u ∧ c u = b u) ∧
      pre ++ [x] = segment g c (as ++ [d]) ∧ g d.2 = x ∧
      Follows G as g ∧ Rejects G as g c ∧
      ((es = as ∧ d = last) ∨
        (∃ cs, es = as ++ d :: cs ∧ ∀ u ∈ c d.2, ¬G.Adj (g d.1) u)) := by
  induction es generalizing seen f b pre with
  | nil =>
    obtain ⟨_, hn, _⟩ := hv
    obtain ⟨g, c, hseen, hx, hc⟩ := assign_fresh hn f b x pre
    exact ⟨[], last, g, c, hseen, by simp [segment, hc, hx], hx, by simp [Follows],
      by simp [Rejects], Or.inl ⟨rfl, rfl⟩⟩
  | cons e es ih =>
    obtain ⟨hp, hn, ht⟩ := hv
    rcases cut_or_miss (G.Adj (f e.1)) pre with hmiss | ⟨q, z, rem, hpre, hq, hz⟩
    · obtain ⟨g, c, hseen, hx, hc⟩ := assign_fresh hn f b x pre
      refine ⟨[], e, g, c, hseen, by simp [segment, hx, hc], hx, by simp [Follows],
        by simp [Rejects], Or.inr ⟨es, rfl, ?_⟩⟩
      simpa only [hc, (hseen _ hp).1] using hmiss
    · obtain ⟨f₁, b₁, hs₁, hz₁, hq₁⟩ := assign_fresh hn f b z q
      obtain ⟨as, d, g, c, hs₂, hseg, hx, hf, hb, hcase⟩ := ih ht f₁ b₁ rem
      have hold (u : V) (hu : u ∈ seen) : g u = f u ∧ c u = b u := by
        have h := hs₂ u (mem_cons_of_mem _ hu)
        exact ⟨h.1.trans (hs₁ u hu).1, h.2.trans (hs₁ u hu).2⟩
      have hnew := hs₂ e.2 (mem_cons_self ..)
      have hg := hnew.1.trans hz₁
      have hc := hnew.2.trans hq₁
      refine ⟨e :: as, d, g, c, hold, ?_, hx, ?_, ?_, ?_⟩
      · calc
          pre ++ [x] = q ++ z :: (rem ++ [x]) := by simp [hpre]
          _ = segment g c ((e :: as) ++ [d]) := by
            rw [hseg]
            simp [segment, hc, hg, List.append_assoc]
      · rw [Follows, forall_mem_cons]
        exact ⟨by simpa only [hg, (hold _ hp).1] using hz, hf⟩
      · rw [Rejects, forall_mem_cons]
        exact ⟨by simpa only [hc, (hold _ hp).1] using hq, hb⟩
      · rcases hcase with ⟨rfl, hlast⟩ | ⟨cs, rfl, hreject⟩
        · exact Or.inl ⟨rfl, hlast⟩
        · exact Or.inr ⟨cs, rfl, hreject⟩

/-- Trace the monitored letter `x` in a scan starting at `y`. Either it ends a
block on an edge of `es` (only earlier edges must be followed), or `es` was
completed before `x` and adding `(r,l)` at `x` gives an injective full scan. -/
theorem trace_or_complete (G : SimpleGraph W) {r l : V} {es : List (V × V)}
    (hv : Valid [r] (es ++ [(r,l)])) {w : List W} {y x : W}
    (hw : w.Nodup) (hy : w.head? = some y) (hx : x ∈ w.tail) (hyx : G.Adj y x) :
    (∃ (as cs : List (V × V)) (e : V × V) (f : V → W) (b : V → List W) (tail : List W),
      es = as ++ e :: cs ∧ w = word r (as ++ [e]) f b tail ∧ f e.2 = x ∧
      Follows G as f ∧ Rejects G (as ++ [e]) f b ∧ G.Adj (f r) x) ∨
    (∃ (f : V → W) (b : V → List W) (tail : List W),
      w = word r (es ++ [(r,l)]) f b tail ∧ f r = y ∧ f l = x ∧
      Follows G (es ++ [(r,l)]) f ∧ Set.InjOn f {v | v ∈ labels r (es ++ [(r,l)])}) := by
  obtain ⟨ws, rfl⟩ := head?_eq_some_iff.mp hy
  obtain ⟨pre, post, hsplit, _⟩ := eq_append_cons_of_mem (show x ∈ ws from hx)
  obtain ⟨as, d, f, b, hseen, hseg, hchild, hf, hb, hcase⟩ :=
    scan_before G x hv (fun _ => y) (fun _ => []) pre
  have hr : f r = y := (hseen r (by simp)).1
  have hword : y :: ws = word r (as ++ [d]) f b post := by
    simp [word, hr, ← hseg, hsplit]
  have hadj : G.Adj (f r) x := hr ▸ hyx
  rcases hcase with ⟨rfl, rfl⟩ | ⟨cs, hes, hreject⟩
  · right
    refine ⟨f, b, post, hword, hr, hchild, ?_, injOn_of_word_nodup (hword ▸ hw)⟩
    rw [Follows, forall_mem_append]
    exact ⟨hf, by simpa [hchild] using hadj⟩
  · left
    refine ⟨as, cs, d, f, b, post, hes, hword, hchild, hf, ?_, hadj⟩
    rw [Rejects, forall_mem_append]
    exact ⟨hb, by simpa using hreject⟩

/-- With the label and edge coverage supplied by `plan_of_tree`, completion
would exhibit a copy of `T` in `G`. Thus absence forces a trace ending at `x`. -/
theorem trace_of_not_isContained (T : SimpleGraph V) (G : SimpleGraph W) {r l : V}
    {es : List (V × V)} (hv : Valid [r] (es ++ [(r,l)]))
    (cover : ∀ v, v ∈ labels r (es ++ [(r,l)]))
    (edges : ∀ a b, T.Adj a b → (a,b) ∈ es ++ [(r,l)] ∨ (b,a) ∈ es ++ [(r,l)])
    (habs : ¬T.IsContained G) {w : List W} {y x : W}
    (hw : w.Nodup) (hy : w.head? = some y) (hx : x ∈ w.tail) (hyx : G.Adj y x) :
    ∃ (as cs : List (V × V)) (e : V × V) (f : V → W) (b : V → List W) (tail : List W),
      es = as ++ e :: cs ∧ w = word r (as ++ [e]) f b tail ∧ f e.2 = x ∧
      Follows G as f ∧ Rejects G (as ++ [e]) f b ∧ G.Adj (f r) x := by
  apply (trace_or_complete G hv hw hy hx hyx).resolve_right
  rintro ⟨f, b, tail, _, _, _, hf, hi⟩
  apply habs
  refine ⟨⟨⟨f, ?_⟩, fun {a b} hab => hi (cover a) (cover b) hab⟩⟩
  intro a b hab
  rcases edges a b hab with h | h
  · exact hf (a,b) h
  · exact (hf (b,a) h).symm

end Erdos548.Scan
