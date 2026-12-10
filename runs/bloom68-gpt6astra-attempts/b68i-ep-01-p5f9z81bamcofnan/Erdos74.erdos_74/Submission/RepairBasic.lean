import Submission.Core

/-! Elementary metric and counting tools for localized repair. -/

open SimpleGraph
namespace E74
namespace Repair
universe u v

variable {V : Type u} {T : Type v}

def bit (b : Bool) : Fin 3 := if b then 1 else 0

@[simp] lemma bit_ne_two (b : Bool) : bit b ≠ 2 := by cases b <;> decide
@[simp] lemma bit_inj {a b : Bool} : bit a = bit b ↔ a = b := by
  cases a <;> cases b <;> decide

def ends (F : Finset (Sym2 V)) : Set V := {x | ∃ e ∈ F, x ∈ e}

def near (G : SimpleGraph V) (S : Set V) (r : ℕ) : Set V :=
  {y | ∃ x ∈ S, G.edist x y ≤ r}

lemma mem_near_self (G : SimpleGraph V) {S : Set V} {x : V} (hx : x ∈ S) (r : ℕ) :
    x ∈ near G S r := ⟨x, hx, by simp⟩

lemma near_mono (G : SimpleGraph V) {S T : Set V} {r s : ℕ}
    (hST : S ⊆ T) (hrs : r ≤ s) : near G S r ⊆ near G T s := by
  rintro x ⟨y, hy, h⟩
  exact ⟨y, hST hy, h.trans (by exact_mod_cast hrs)⟩

lemma near_add (G : SimpleGraph V) {S : Set V} {x y : V} {r s : ℕ}
    (hx : x ∈ near G S r) (hxy : G.edist x y ≤ s) : y ∈ near G S (r+s) := by
  obtain ⟨z, hz, hzx⟩ := hx
  refine ⟨z, hz, (G.edist_triangle (v := x)).trans ?_⟩
  simpa only [Nat.cast_add] using add_le_add hzx hxy

lemma near_adj (G : SimpleGraph V) {S : Set V} {x y : V} {r : ℕ}
    (hx : x ∈ near G S r) (hxy : G.Adj x y) : y ∈ near G S (r+1) :=
  near_add G hx (by simp [edist_eq_one_iff_adj.mpr hxy])

lemma ends_mono {F H : Finset (Sym2 V)} (h : F ⊆ H) : ends F ⊆ ends H := by
  rintro x ⟨e, he, hx⟩
  exact ⟨e, h he, hx⟩

@[simp] lemma ends_union [DecidableEq V] (F H : Finset (Sym2 V)) : ends (F ∪ H) = ends F ∪ ends H := by
  classical
  ext x
  simp only [ends, Set.mem_ofPred_eq, Finset.mem_union, Set.mem_union]
  aesop

lemma ends_nonempty {F : Finset (Sym2 V)} (hF : F.Nonempty) : (ends F).Nonempty := by
  obtain ⟨e, he⟩ := hF
  induction e using Sym2.inductionOn with | _ x y =>
    exact ⟨x, s(x,y), he, by simp⟩

@[simp] lemma mem_badEdges [Fintype V] (G : SimpleGraph V) (c : V → Bool) (x y : V) :
    s(x,y) ∈ badEdges G c ↔ G.Adj x y ∧ c x = c y := by
  classical
  change s(x,y) ∈ (badGraph G c).edgeFinset ↔ _
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  rfl

lemma bad_left [Fintype V] {G : SimpleGraph V} {c : V → Bool} {x y : V}
    (h : G.Adj x y) (hc : c x = c y) : x ∈ ends (badEdges G c) :=
  ⟨s(x,y), (mem_badEdges _ _ _ _).mpr ⟨h,hc⟩, by simp⟩

lemma card_ends_le [Fintype V] (F : Finset (Sym2 V)) :
    (ends F).toFinite.toFinset.card ≤ 2 * F.card := by
  classical
  have he : (ends F).toFinite.toFinset = F.biUnion Sym2.toFinset := by
    ext x
    simp [ends]
  rw [he]
  calc
    _ ≤ ∑ e ∈ F, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ F, 2 := Finset.sum_le_sum fun e _ => by rw [Sym2.card_toFinset]; split <;> omega
    _ = 2 * F.card := by simp [Nat.mul_comm]

lemma edist_map_le {G : SimpleGraph V} {H : SimpleGraph T} (f : G →g H) (x y : V) :
    H.edist (f x) (f y) ≤ G.edist x y := by
  by_cases h : G.edist x y = ⊤
  · simp [h]
  · obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top h
    exact (p.map f).edist_le.trans_eq (by simpa using hp)

lemma edist_induce_le (G : SimpleGraph V) (S : Set V) (x y : S) :
    G.edist x.val y.val ≤ (G.induce S).edist x y :=
  edist_map_le (SimpleGraph.Embedding.induce S).toHom x y

lemma bad_card_le_map [Fintype V] [Fintype T] {G : SimpleGraph V} {H : SimpleGraph T}
    (f : V → T) (hinj : Function.Injective f)
    (hf : ∀ ⦃x y⦄, G.Adj x y → H.Adj (f x) (f y)) (d : T → Bool) :
    (badEdges G (d ∘ f)).card ≤ (badEdges H d).card := by
  classical
  apply Finset.card_le_card_of_injOn (Sym2.map f)
  · intro e he
    induction e using Sym2.inductionOn with | _ x y =>
      have hh := (mem_badEdges G (d ∘ f) x y).mp he
      exact (mem_badEdges H d (f x) (f y)).mpr ⟨hf hh.1, hh.2⟩
  · exact (Sym2.map.injective hinj).injOn

lemma bad_ends_map [Fintype V] [Fintype T] {G : SimpleGraph V} {H : SimpleGraph T}
    (f : V → T) (hf : ∀ ⦃x y⦄, G.Adj x y → H.Adj (f x) (f y))
    (d : T → Bool) {z : V} (hz : z ∈ ends (badEdges G (d ∘ f))) :
    f z ∈ ends (badEdges H d) := by
  obtain ⟨e,he,hze⟩ := hz
  induction e using Sym2.inductionOn with | _ x y =>
    have hh := (mem_badEdges G (d ∘ f) x y).mp he
    have he' := (mem_badEdges H d (f x) (f y)).mpr ⟨hf hh.1,hh.2⟩
    refine ⟨s(f x,f y),he',?_⟩
    rcases Sym2.mem_iff.mp hze with rfl | rfl <;> simp

lemma localSmall_induce [Fintype V] {G : SimpleGraph V} (h : LocalSmall G) (S : Set V) [Fintype S] :
    LocalSmall (G.induce S) := by
  classical
  intro x m hm
  let A := cball (G.induce S) x (2*16^m)
  let B := cball G x.val (2*16^m)
  have hin (z : A) : z.val.val ∈ B :=
    (edist_induce_le G S x z.val).trans z.property
  let f : A → B := fun z => ⟨z.val.val, hin z⟩
  have hf : Function.Injective f := by
    intro z z' he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : B => z.val) he))
  obtain ⟨d, hd⟩ := h x.val m hm
  exact ⟨d ∘ f, (bad_card_le_map (G := (G.induce S).induce A) (H := G.induce B) f hf (fun {_ _} hxy => hxy) d).trans hd⟩

lemma pow_mono {a b : ℕ} (h : a ≤ b) : 16^a ≤ 16^b := Nat.pow_le_pow_right (by omega) h

lemma pow_merge {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 * (16^a + 16^b) + 1 ≤ 16^(a+b) := by
  have hA : 16 ≤ 16^a := by simpa using pow_mono ha
  have hB : 16 ≤ 16^b := by simpa using pow_mono hb
  rw [pow_add]
  nlinarith [Nat.mul_le_mul (show 14 ≤ 16^a - 2 by omega)
    (show 14 ≤ 16^b - 2 by omega)]

lemma linear_le_pow (s : ℕ) : 4*s+2 ≤ 16^s + 1 := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [pow_succ]
    have := Nat.one_le_pow s 16 (by omega)
    omega

lemma annulus_bound {m : ℕ} (hm : 2 ≤ m) :
    (2*(m/2)+1)*(16^(m/2)+4) ≤ 16^m := by
  let s := m/2
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hsm : s+s ≤ m := by dsimp [s]; omega
  have hp : 16 ≤ 16^s := by simpa using pow_mono hs
  have hl := linear_le_pow s
  have hpow := pow_mono hsm
  rw [pow_add] at hpow
  dsimp only [s] at *
  nlinarith

/-- Among more disjoint shells than points, one shell misses all points. -/
lemma empty_shell [Fintype V] (G : SimpleGraph V) (S : Set V) (E : Finset V)
    (q w : ℕ) (hcard : E.card < q) :
    ∃ j < q, ∀ x ∈ E, x ∈ near G S ((j+1)*w) → x ∈ near G S (j*w) := by
  classical
  by_contra! h
  have hex (j : Fin q) : ∃ x ∈ E,
      x ∈ near G S ((j.val+1)*w) ∧ x ∉ near G S (j.val*w) := by
    simpa using h j.val j.isLt
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hijlt | hjilt
    · have hle : (i.val+1)*w ≤ j.val*w := Nat.mul_le_mul_right w (by omega)
      exact (hf j).2.2 (near_mono G (Set.Subset.rfl) hle (hij ▸ (hf i).2.1))
    · have hle : (j.val+1)*w ≤ i.val*w := Nat.mul_le_mul_right w (by omega)
      exact (hf i).2.2 (near_mono G (Set.Subset.rfl) hle (hij.symm ▸ (hf j).2.1))
  have hle : q ≤ E.card := by
    simpa using Fintype.card_le_of_injective (fun j : Fin q => (⟨f j, (hf j).1⟩ : E))
      (fun i j h => hinj (congrArg Subtype.val h))
  omega

end Repair
end E74
