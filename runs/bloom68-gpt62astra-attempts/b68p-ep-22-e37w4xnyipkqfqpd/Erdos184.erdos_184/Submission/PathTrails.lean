import Submission.PathPieces

/-! # Absorbing a longest trail

We keep one or two ends at every vertex, counting both ends of a temporary
singleton path. Removing the edges of a longest trail isolates both of its
endpoints. In the open case we start a singleton at the first endpoint and
leave the last one uncovered. Transferring an end along the trail then gives
one end at each. For a closed trail the net change of ends is zero.
-/
namespace EG.PathDecomp

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
private theorem singletonPath {S : Finset V} (x : V) (hx : x ∈ S) :
    Pack S 0 ({x}+{x}) := by
  exact Pack.one (p := [x]) ⟨by simp, by simp, by simpa using hx⟩

private theorem emptyEdges (S : Finset V) : Pack S 0 (S.val + S.val) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Pack.nil (S := (∅ : Finset V)))
  | @insert x S hx ih =>
    have h := (singletonPath x (Finset.mem_insert_self x S)).add (ih.mono (Finset.subset_insert ..))
    rw [Finset.insert_val_of_notMem hx]
    simpa only [Multiset.singleton_add, Multiset.cons_add, Multiset.add_cons, zero_add] using h

/-- Apply the transfer lemma successively to the (not necessarily vertex-simple) trail. -/
private theorem along (S : Finset V) (x : V) (l : List V) (r : V) (e t)
    (hp : Pack S e t) (hc : S.val + {x} ≤ t + {r}) (hd : (e + trace (x::l)).Nodup)
    (hon : ∀ a b, s(a,b) ∈ trace (x::l) → a ∈ S ∧ b ∈ S ∧ a ≠ b) :
    ∃ t', Pack S (e + trace (x::l)) t' ∧ t' + {x} = t + {l.getLastD x} := by
  induction l generalizing x e t with
  | nil => exact ⟨t, by simpa [trace] using hp, rfl⟩
  | cons y l ih =>
    change (e + ({s(x,y)} + trace (y::l))).Nodup at hd
    rw [← add_assoc] at hd
    obtain ⟨hx, hy, hxy⟩ := hon x y (by simp [trace])
    have h₁ : (e + {s(y,x)}).Nodup := by rw [Sym2.eq_swap]; exact (Multiset.nodup_add.mp hd).1
    obtain ⟨t₁, hp₁, he₁⟩ := transfer hp hy hx hxy h₁ hc
    rw [Sym2.eq_swap (a := y) (b := x)] at hp₁
    have hc₁ : S.val + {y} ≤ t₁ + {r} := by
      apply (add_le_add_iff_right ({x} : Multiset V)).mp
      calc
        _ = (S.val + {x}) + {y} := by ac_rfl
        _ ≤ (t + {r}) + {y} := add_le_add_left hc _
        _ = (t + {y}) + {r} := by ac_rfl
        _ = _ := by rw [← he₁]; ac_rfl
    obtain ⟨t₂, hp₂, he₂⟩ := ih y _ _ hp₁ hc₁ hd fun a b h =>
      hon a b (Multiset.mem_add.mpr (.inr h))
    refine ⟨t₂, ?_, ?_⟩
    · simpa only [trace, add_assoc] using hp₂
    · rw [List.getLastD_cons]
      apply add_right_cancel (b := ({y} : Multiset V))
      calc
        _ = (t₂ + {y}) + {x} := by ac_rfl
        _ = (t₁ + {x}) + {l.getLastD y} := by rw [he₂]; ac_rfl
        _ = _ := by rw [he₁]; ac_rfl

/-- Both ends of a longest edge-simple trail have no unused incident edge. -/
private theorem longest (E : Edges V) (hne : E.Nonempty) :
    ∃ (x : V) (l : List V), 0 < l.length ∧ trace (x::l) ≤ E.val ∧
      (∀ w, s(x,w) ∉ E.val - trace (x::l)) ∧
      (∀ w, s(l.getLastD x,w) ∉ E.val - trace (x::l)) := by
  classical
  let P (n : ℕ) := ∃ (x : V) (l : List V), l.length = n ∧ trace (x::l) ≤ E.val
  have p₁ : P 1 := by
    obtain ⟨d, hd⟩ := hne
    induction d using Sym2.inductionOn with
    | _ x y => exact ⟨x, [y], rfl, by simpa [trace] using (Multiset.singleton_le.mpr hd)⟩
  have hcard : 1 ≤ E.card := Finset.card_pos.mpr hne
  obtain ⟨x, l, hlen, hsub⟩ := Nat.findGreatest_spec (P := P) hcard p₁
  have hpos : 0 < l.length := hlen ▸ Nat.le_findGreatest hcard p₁
  have maxlen (z : V) (q : List V) (hq : trace (z::q) ≤ E.val) : q.length ≤ l.length := by
    rw [hlen]; apply Nat.le_findGreatest _ (show P q.length from ⟨z,q,rfl,hq⟩)
    simpa only [trace_card, Finset.card_val] using Multiset.card_le_card hq
  have blocked (z : V) (q : List V) (he : trace (z::q) = trace (x::l)) (w : V) :
      s(z,w) ∉ E.val - trace (x::l) := by
    intro hw
    have h : {s(w,z)} ≤ E.val - trace (x::l) := Multiset.singleton_le.mpr (Sym2.eq_swap ▸ hw)
    have hh : trace (w::z::q) ≤ E.val := by
      change {s(w,z)} + trace (z::q) ≤ _
      rw [he, ← tsub_add_cancel_of_le hsub]; exact add_le_add_left h _
    have hc := congrArg Multiset.card he
    simp only [trace_card] at hc
    simpa [hc] using maxlen w (z::q) hh
  refine ⟨x, l, hpos, hsub, blocked x l rfl, ?_⟩
  have hhead : (x::l).reverse.head? = some (l.getLastD x) := by simp
  obtain ⟨q, hq⟩ := List.head?_eq_some_iff.mp hhead
  apply blocked _ q
  rw [← hq, trace_reverse]

omit [DecidableEq V] in
private theorem trail_verts {S : Finset V} {x : V} {l : List V} (hp : 0 < l.length)
    (hon : ∀ a b, s(a,b) ∈ trace (x::l) → a ∈ S ∧ b ∈ S ∧ a ≠ b) :
    x ∈ S ∧ l.getLastD x ∈ S := by
  induction l generalizing x with
  | nil => simp at hp
  | cons y l ih =>
    have h := hon x y (by simp [trace])
    cases l with
    | nil => exact ⟨h.1, h.2.1⟩
    | cons z l =>
      rw [List.getLastD_cons]
      exact ⟨h.1, (ih (x := y) (by simp) (fun a b h =>
        hon a b (Multiset.mem_add.mpr (.inr h)))).2⟩

/-- The auxiliary decomposition with temporary zero-edge paths. -/
theorem saturated (E : Edges V) (S : Finset V) (hon : On E S) :
    ∃ t, Pack S E.val t ∧ S.val ≤ t ∧ t ≤ S.val + S.val := by
  classical
  by_cases h0 : E = ∅
  · subst E; exact ⟨_, emptyEdges S, le_self_add, le_rfl⟩
  obtain ⟨x, l, hpos, hsub, hleft, hright⟩ := longest E (Finset.nonempty_iff_ne_empty.mpr h0)
  let y := l.getLastD x
  let F : Edges V := ⟨E.val - trace (x::l), Multiset.nodup_of_le tsub_le_self E.nodup⟩
  have he : F.val + trace (x::l) = E.val := tsub_add_cancel_of_le hsub
  have hf : F.val ≤ E.val := (show F.val ≤ F.val + trace (x::l) from le_self_add).trans_eq he
  have fsmall : F.card < E.card := by
    have hh := congrArg Multiset.card he
    simp only [Multiset.card_add, trace_card] at hh
    change F.val.card < E.val.card; omega
  have onpath := fun (a b : V) (h : s(a,b) ∈ trace (x::l)) => hon a b (Multiset.mem_of_le hsub h)
  have hd : (F.val + trace (x::l)).Nodup := he ▸ E.nodup
  have onF : On F S := fun a b h => hon a b (Multiset.mem_of_le hf h)
  by_cases hxy : x = y
  · obtain ⟨t, ht, hlo, hhi⟩ := saturated F S onF
    obtain ⟨t', ht', he'⟩ := along S x l x _ _ ht (add_le_add_left hlo _) hd onpath
    change t' + {x} = t + {y} at he'
    rw [← hxy] at he'; have h := add_right_cancel he'; subst t'
    exact ⟨_, he ▸ ht', hlo, hhi⟩
  · let R := (S.erase x).erase y
    obtain ⟨hx, hy⟩ := trail_verts hpos onpath
    have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
    have hS : S.val = R.val + {x} + {y} := by
      have h₁ := Multiset.cons_erase (show x ∈ S.val from hx)
      have h₂ := Multiset.cons_erase (show y ∈ (S.erase x).val from hy')
      change S.val = (((S.erase x).val.erase y + {x}) + {y})
      rw [add_right_comm, add_comm _ ({y} : Multiset V), Multiset.singleton_add, h₂,
        add_comm _ ({x} : Multiset V), Multiset.singleton_add]
      exact h₁.symm
    have onR : On F R := by
      intro a b hab
      obtain ⟨ha, hb, hn⟩ := onF a b hab
      have exclude (z w : V) (h : s(z,w) ∈ F) : z ≠ x ∧ z ≠ y :=
        ⟨by rintro rfl; exact hleft w h, by rintro rfl; exact hright w h⟩
      obtain ⟨hax, hay⟩ := exclude a b hab
      obtain ⟨hbx, hby⟩ := exclude b a (Sym2.eq_swap ▸ hab)
      exact ⟨Finset.mem_erase.mpr ⟨hay, Finset.mem_erase.mpr ⟨hax, ha⟩⟩,
        Finset.mem_erase.mpr ⟨hby, Finset.mem_erase.mpr ⟨hbx, hb⟩⟩, hn⟩
    obtain ⟨t, ht, hlo, hhi⟩ := saturated F R onR
    have ht₀ : Pack S F.val (t + ({x}+{x})) := by
      have hrS : R ⊆ S := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
      simpa only [add_zero] using (ht.mono hrS).add (singletonPath x hx)
    have hc : S.val + {x} ≤ (t + ({x}+{x})) + {y} := by
      rw [hS]; simpa only [add_left_comm, add_assoc, add_comm] using
        (add_le_add_left hlo (({x}+{x}) + {y}))
    obtain ⟨t', ht', he'⟩ := along S x l y _ _ ht₀ hc hd onpath
    have et : t' = t + {x} + {y} := by
      apply add_right_cancel (b := ({x} : Multiset V))
      rw [he']; change t + ({x}+{x}) + {y} = _; ac_rfl
    refine ⟨t', he ▸ ht', ?_, ?_⟩
    · rw [hS, et]; exact add_le_add_left (add_le_add_left hlo _) _
    · rw [hS, et]
      calc
        _ ≤ R.val + R.val + {x} + {y} := add_le_add_left (add_le_add_left hhi _) _
        _ ≤ (R.val + R.val + {x} + {y}) + ({x} + {y}) := le_self_add
        _ = _ := by ac_rfl
termination_by E.card

end EG.PathDecomp
