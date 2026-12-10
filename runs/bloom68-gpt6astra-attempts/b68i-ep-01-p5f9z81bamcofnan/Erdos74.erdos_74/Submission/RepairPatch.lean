import Submission.RepairClusters

/-!
# Buffered local recolorings

For a free shell between radii `b` and `b + R + 4`, set `a = b + R + 2`.
The repair region is `N_a ∪ (N_(a+1) ∩ {c = true})`; the separator is
`(N_(a+2) \ N_a) ∩ {c = false}`. Original binary goodness makes the
separator independent and forces every boundary edge through it. New errors
lie in `N_b`, so recursive third-color vertices cannot reach the separator.
-/

open SimpleGraph
namespace E74.Repair
universe u
variable {V : Type u}

/-- A proper recoloring whose support stays near the old error endpoints. -/
def Localized [Fintype V] (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∃ p : V → Fin 3, (∀ x y, G.Adj x y → p x ≠ p y) ∧
    ∀ x, p x ≠ bit (c x) →
      x ∈ near G (ends (badEdges G c)) (16^(badEdges G c).card)

/-- A patch fixes every edge incident with its neighborhood and changes nothing outside. -/
def Patch (G : SimpleGraph V) (c : V → Bool) (F : Finset (Sym2 V)) : Prop :=
  ∃ p : V → Fin 3,
    (∀ x, x ∉ near G (ends F) (16^F.card) → p x = bit (c x)) ∧
    ∀ x ∈ near G (ends F) (16^F.card), ∀ y, G.Adj x y → p x ≠ p y

/-- Abstract gluing across an independent separator using the third color. -/
lemma glue_separator {G : SimpleGraph V} {c : V → Bool} {U W I : Set V}
    (hWU : W ⊆ U) (hIU : I ⊆ U)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hboundary : ∀ x ∈ W, ∀ y, G.Adj x y → y ∉ W → y ∈ I)
    (herrors : ∀ x ∈ U, ∀ y, G.Adj x y → c x = c y → x ∈ W)
    (q : W → Fin 3)
    (hq : ∀ x y : W, (G.induce W).Adj x y → q x ≠ q y)
    (hbuffer : ∀ x : W, ∀ y ∈ I, G.Adj x.val y → q x ≠ 2) :
    ∃ p : V → Fin 3, (∀ x, x ∉ U → p x = bit (c x)) ∧
      ∀ x ∈ U, ∀ y, G.Adj x y → p x ≠ p y := by
  classical
  let p : V → Fin 3 := fun x => if hx : x ∈ W then q ⟨x,hx⟩ else
    if x ∈ I then 2 else bit (c x)
  refine ⟨p, ?_, ?_⟩
  · intro x hx
    have hxW : x ∉ W := fun h => hx (hWU h)
    have hxI : x ∉ I := fun h => hx (hIU h)
    simp [p,hxW,hxI]
  · intro x hxU y hxy
    by_cases hxW : x ∈ W
    · by_cases hyW : y ∈ W
      · simpa [p,hxW,hyW] using hq ⟨x,hxW⟩ ⟨y,hyW⟩ hxy
      · have hyI := hboundary x hxW y hxy hyW
        simpa [p,hxW,hyW,hyI] using hbuffer ⟨x,hxW⟩ y hyI hxy
    · by_cases hyW : y ∈ W
      · have hxI := hboundary y hyW x hxy.symm hxW
        simpa [p,hxW,hyW,hxI] using (hbuffer ⟨y,hyW⟩ x hxI hxy.symm).symm
      · by_cases hxI : x ∈ I
        · by_cases hyI : y ∈ I
          · exact (hI x hxI y hyI hxy).elim
          · simpa [p,hxW,hyW,hxI,hyI] using (bit_ne_two (c y)).symm
        · by_cases hyI : y ∈ I
          · simp [p,hxW,hyW,hxI,hyI]
          · have hne : c x ≠ c y := fun h => hxW (herrors x hxU y hxy h)
            simpa [p,hxW,hyW,hxI,hyI] using (bit_inj.ne.mpr hne)

lemma singleton_patch {G : SimpleGraph V} {c : V → Bool} {F : Finset (Sym2 V)}
    (hcard : F.card = 1)
    (hisol : ∀ x ∈ near G (ends F) (16^F.card), ∀ y,
      G.Adj x y → c x = c y → s(x,y) ∈ F) : Patch G c F := by
  classical
  obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp hcard
  induction e using Sym2.inductionOn with | _ a b =>
    have ha : a ∈ ends {s(a,b)} := ⟨s(a,b), by simp, by simp⟩
    have haU := mem_near_self G ha (16^({s(a,b)} : Finset (Sym2 V)).card)
    let p : V → Fin 3 := fun x => if x = a then 2 else bit (c x)
    refine ⟨p, ?_, ?_⟩
    · intro x hx
      have hxa : x ≠ a := by intro h; subst x; exact hx haU
      simp [p,hxa]
    · intro x hx y hxy
      by_cases hxa : x = a
      · subst x
        have hya : y ≠ a := hxy.ne.symm
        simpa [p,hya] using (bit_ne_two (c y)).symm
      · by_cases hya : y = a
        · subst y
          simp [p,hxa]
        · have hc : c x ≠ c y := by
            intro hc
            have he := Finset.mem_singleton.mp (hisol x hx y hxy hc)
            have ham : a ∈ s(x,y) := by rw [he]; simp
            simp only [Sym2.mem_iff] at ham
            exact ham.elim (fun h => hxa h.symm) (fun h => hya h.symm)
          simpa [p,hxa,hya] using (bit_inj.ne.mpr hc)

/-- Repair a compact cluster, using smaller localized repairs inside its separator. -/
lemma compact_patch [Fintype V] {G : SimpleGraph V} {c : V → Bool}
    (hlocal : LocalSmall G) {F : Finset (Sym2 V)} (hF : F.Nonempty)
    (hcompact : Compact G F)
    (hisol : ∀ x ∈ near G (ends F) (16^F.card), ∀ y,
      G.Adj x y → c x = c y → s(x,y) ∈ F)
    (hrec : ∀ (W : Set V) [Fintype W] (d : W → Bool), (badEdges (G.induce W) d).card < F.card →
        Localized (G.induce W) d) : Patch G c F := by
  classical
  by_cases hsingle : F.card = 1
  · exact singleton_patch hsingle hisol
  have hm : 2 ≤ F.card := by have := Finset.card_pos.mpr hF; omega
  let m := F.card
  let s := m / 2
  let R := 16^s
  let w := R + 4
  let S := ends F
  let U := near G S (16^m)
  have hslt : s < m := by dsimp [s,m]; omega
  obtain ⟨x,hx⟩ := ends_nonempty hF
  let J := cball G x (2*16^m)
  have hUJ : U ⊆ J := by
    rintro z ⟨y,hy,hyz⟩
    change G.edist x z ≤ (2*16^m : ℕ)
    calc
      G.edist x z ≤ G.edist x y + G.edist y z := G.edist_triangle
      _ ≤ (16^m : ℕ) + (16^m : ℕ) := add_le_add (hcompact x hx y hy) hyz
      _ = (2*16^m : ℕ) := by push_cast; ring
  obtain ⟨d,hd⟩ := hlocal x m hm
  let E := ((ends (badEdges (G.induce J) d)).toFinite.toFinset).image Subtype.val
  have hEcard : E.card ≤ 2*s := by
    calc
      E.card ≤ (ends (badEdges (G.induce J) d)).toFinite.toFinset.card := Finset.card_image_le
      _ ≤ 2 * (badEdges (G.induce J) d).card := card_ends_le _
      _ ≤ 2*s := Nat.mul_le_mul_left 2 hd
  obtain ⟨j,hj,hfree⟩ := empty_shell G S E (2*s+1) w (by omega)
  let b := j*w
  let a := b+R+2
  have halast : a+2 = (j+1)*w := by dsimp [a,b,w]; ring
  have hlast : a+2 ≤ 16^m := by
    rw [halast]
    calc
      (j+1)*w ≤ (2*s+1)*w := Nat.mul_le_mul_right w (by omega)
      _ ≤ 16^m := annulus_bound hm
  let W : Set V := {z | z ∈ near G S a ∨ (z ∈ near G S (a+1) ∧ c z = true)}
  let I : Set V := {z | z ∈ near G S (a+2) ∧ z ∉ near G S a ∧ c z = false}
  have hSW : S ⊆ W := fun z hz => Or.inl (mem_near_self G hz a)
  have hWN : W ⊆ near G S (a+1) := by
    intro z hz
    rcases hz with hz | hz
    · exact near_mono G Set.Subset.rfl (by omega) hz
    · exact hz.1
  have hWU : W ⊆ U := fun z hz => near_mono G Set.Subset.rfl (by omega) (hWN hz)
  have hIU : I ⊆ U := fun z hz => near_mono G Set.Subset.rfl hlast hz.1
  have herrors : ∀ z ∈ U, ∀ y, G.Adj z y → c z = c y → z ∈ W := by
    intro z hz y hzy hc
    exact hSW ⟨s(z,y),hisol z hz y hzy hc,by simp⟩
  have hI : ∀ z ∈ I, ∀ y ∈ I, ¬ G.Adj z y := by
    intro z hz y hy hzy
    have he := hisol z (hIU hz) y hzy (hz.2.2.trans hy.2.2.symm)
    exact hz.2.1 (mem_near_self G (show z ∈ S from ⟨s(z,y),he,by simp⟩) a)
  have hboundary : ∀ z ∈ W, ∀ y, G.Adj z y → y ∉ W → y ∈ I := by
    intro z hz y hzy hyW
    have hyN : y ∈ near G S (a+2) := by
      simpa [Nat.add_assoc] using near_adj G (hWN hz) hzy
    have hynot : y ∉ near G S a := fun h => hyW (Or.inl h)
    have hyc : c y = false := by
      cases hc : c y with
      | false => rfl
      | true =>
        exfalso
        rcases hz with hz | hz
        · exact hyW (Or.inr ⟨near_adj G hz hzy,hc⟩)
        · have he := hisol z (hWU (Or.inr hz)) y hzy (hz.2.trans hc.symm)
          exact hyW (hSW ⟨s(z,y),he,by simp⟩)
    exact ⟨hyN,hynot,hyc⟩
  let f : W → J := fun z => ⟨z.val,hUJ (hWU z.property)⟩
  have hfinj : Function.Injective f := by
    intro z z' h
    exact Subtype.ext (congrArg (fun z : J => z.val) h)
  let dW : W → Bool := d ∘ f
  have hdW : (badEdges (G.induce W) dW).card ≤ s := by
    exact (bad_card_le_map (G := G.induce W) (H := G.induce J) f hfinj
      (fun {_ _} hxy => hxy) d).trans hd
  have hsmall : (badEdges (G.induce W) dW).card < F.card := hdW.trans_lt hslt
  obtain ⟨q,hq,hsupport⟩ := hrec W dW hsmall
  have hnew : ∀ z : W, z ∈ ends (badEdges (G.induce W) dW) →
      z.val ∈ near G S b := by
    intro z hz
    have hzJ : f z ∈ ends (badEdges (G.induce J) d) :=
      bad_ends_map (G := G.induce W) (H := G.induce J) f (fun {_ _} hxy => hxy) d hz
    have hzE : z.val ∈ E := by
      apply Finset.mem_image.mpr
      refine ⟨f z, ?_, rfl⟩
      simpa using hzJ
    apply hfree z.val hzE
    rw [← halast]
    exact near_mono G Set.Subset.rfl (by omega) (hWN z.property)
  have hbuffer : ∀ z : W, ∀ y ∈ I, G.Adj z.val y → q z ≠ 2 := by
    intro z y hy hzy hqz
    have hchange : q z ≠ bit (dW z) := by rw [hqz]; exact (bit_ne_two _).symm
    obtain ⟨v,hv,hvz⟩ := hsupport z hchange
    have hdist : G.edist v.val z.val ≤ (R : ℕ) := by
      exact (edist_induce_le G W v z).trans (hvz.trans (by exact_mod_cast pow_mono hdW))
    have hzN := near_add G (hnew v hv) hdist
    have hyN := near_adj G hzN hzy
    exact hy.2.1 (near_mono G Set.Subset.rfl (show b+R+1 ≤ a by dsimp [a]; omega) hyN)
  exact glue_separator hWU hIU hI hboundary herrors q hq hbuffer

end E74.Repair
