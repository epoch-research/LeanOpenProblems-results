import Submission.BatchesColor

/-! Number the colors that survive trimming, and number their fans. Trimming
*every* color to an even size (including pure colors) simplifies orientation
and still loses at most one fan per color. -/

open SimpleGraph
open scoped Classical
namespace Weighted184.Batches
noncomputable section
universe u
variable {V : Type u}

private def reverseFan (f : Fan V) : Fan V := ⟨f.b,f.m,f.a⟩
def orient (n : ℕ) (f : Fan V) := if n % 2 = 0 then f else reverseFan f

@[simp] theorem orient_edges (n : ℕ) (f : Fan V) : (orient n f).edges = f.edges := by
  unfold orient
  split
  · rfl
  · change ({s(f.b,f.m), s(f.m,f.a)} : Finset _) = {s(f.a,f.m), s(f.m,f.b)}
    rw [Sym2.eq_swap (a := f.b) (b := f.m),Sym2.eq_swap (a := f.m) (b := f.a),Finset.pair_comm]

@[simp] theorem orient_verts (n : ℕ) (f : Fan V) : (orient n f).verts = f.verts := by
  unfold orient
  split
  · rfl
  · ext v
    simp only [Fan.verts,reverseFan,Finset.mem_insert,Finset.mem_singleton]
    tauto

theorem orient_adj {F : SimpleGraph V} (n : ℕ) {f : Fan V}
    (ha : F.Adj f.a f.m ∧ F.Adj f.m f.b ∧ f.a ≠ f.b) :
    F.Adj (orient n f).a (orient n f).m ∧ F.Adj (orient n f).m (orient n f).b ∧
      (orient n f).a ≠ (orient n f).b := by
  unfold orient; split
  · exact ha
  · exact ⟨ha.2.1.symm,ha.1.symm,Ne.symm ha.2.2⟩

theorem orient_ends {T : Finset V} (n : ℕ) {f : Fan V} (he : f.a ∈ T ∧ f.b ∈ T) :
    (orient n f).a ∈ T ∧ (orient n f).b ∈ T := by
  unfold orient; split
  · exact he
  · exact he.symm

private theorem succ_mod {i n : ℕ} (hi : i < n) :
    (i+1) % n = if i+1 = n then 0 else i+1 := by
  split_ifs with he
  · simp [he]
  · exact Nat.mod_eq_of_lt (by omega)

theorem nxt_injective (A : Scheme V) : Function.Injective A.nxt := by
  rintro ⟨j,i⟩ ⟨k,l⟩ he
  obtain rfl : j = k := congrArg Sigma.fst he
  apply congrArg (Sigma.mk j)
  apply Fin.ext
  have hm : (i.val+1) % A.len j = (l.val+1) % A.len j := congrArg (fun t : A.Idx => t.2.val) he
  rw [succ_mod i.isLt,succ_mod l.isLt] at hm
  split_ifs at hm <;> omega

private theorem nxt_even {A : Scheme V} (i : A.Idx) (hlen : A.len i.1 % 2 = 0) :
    (A.nxt i).2.val % 2 = 0 ↔ i.2.val % 2 ≠ 0 := by
  change ((i.2.val+1) % A.len i.1) % 2 = 0 ↔ _
  rw [succ_mod i.2.isLt]; split <;> omega

def lost (P : Finset (Fan V)) {A : Scheme V} (raw : A.Idx → Fan V) :=
  P.filter fun f => ¬∃ i, raw i = f

structure Layout (P : Finset (Fan V)) (key : Fan V → Bin V) (bins : Finset (Bin V))
    (h : ℕ) (A : Scheme V) (raw : A.Idx → Fan V) : Prop where
  mem : ∀ i, raw i ∈ P
  inj : Function.Injective raw
  body : ∀ i, A.body i = orient i.2.val (raw i)
  batch : ∀ i j : A.Idx, i.1 = j.1 → key (raw i) = key (raw j)
  short : ∀ j, A.len j ≤ h
  even : ∀ j, A.len j % 2 = 0
  count : A.n ≤ bins.card
  trim : (lost P raw).card ≤ bins.card

variable {P : Finset (Fan V)} {label : V → Finset V} {key : Fan V → Bin V}
  {bins : Finset (Bin V)} {h : ℕ}

theorem layout (C : Colored P label key bins h) :
    ∃ (A : Scheme V) (raw : A.Idx → Fan V), Layout P key bins h A raw := by
  classical
  let pool (k) := P.filter fun f => key f = k
  let len (k) := (pool k).card / 2 * 2
  have leSize (k) : len k ≤ (pool k).card := Nat.div_mul_le_self ..
  let live := bins.filter fun k => 0 < len k
  let dec := live.equivFin.symm
  let get (j : Fin live.card) (i : Fin (len (dec j).val)) : Fan V :=
    (((pool (dec j).val).equivFin.symm (i.castLE (leSize _))).val)
  have liveMem (j) := Finset.mem_filter.mp (dec j).prop
  let A : Scheme V := ⟨live.card, fun j => len (dec j).val, fun j => (liveMem j).2,
    fun j i => orient i.val (get j i)⟩
  let raw (i : A.Idx) := get i.1 i.2
  have inPool (i : A.Idx) : raw i ∈ pool (dec i.1).val :=
    ((pool _).equivFin.symm (i.2.castLE (leSize _))).prop
  have eqKey (i : A.Idx) : key (raw i) = (dec i.1).val := (Finset.mem_filter.mp (inPool i)).2
  refine ⟨A,raw,⟨fun i => (Finset.mem_filter.mp (inPool i)).1,?_,fun _ => rfl,?_,?_,?_,?_,?_⟩⟩
  · rintro ⟨j,i⟩ ⟨k,l⟩ e
    have ek : (dec j).val = (dec k).val := (eqKey ⟨j,i⟩).symm.trans ((congrArg key e).trans (eqKey ⟨k,l⟩))
    obtain rfl : j = k := dec.injective (Subtype.ext ek)
    apply congrArg (Sigma.mk j)
    exact Fin.castLE_injective (leSize _) ((pool _).equivFin.symm.injective (Subtype.ext e))
  · intro i j he; rw [eqKey,eqKey,he]
  · intro j; exact (leSize _).trans (C.small _ (liveMem j).1)
  · intro j; exact Nat.mul_mod_left _ _
  · exact Finset.card_filter_le ..
  · have seen (k : live) (f : pool k.val) (hl : ((pool k.val).equivFin f).val < len k.val) :
        ∃ i, raw i = f.val := by
      obtain ⟨j,rfl⟩ := dec.surjective k
      let i : Fin (len (dec j).val) := ⟨((pool _).equivFin f).val,hl⟩
      refine ⟨⟨j,i⟩,?_⟩
      exact congrArg Subtype.val ((pool _).equivFin.symm_apply_apply f)
    have invisible (k) (hk : k ∈ bins) (f : pool k) (hn : ¬∃ i, raw i = f.val) :
        len k ≤ ((pool k).equivFin f).val := by
      by_contra! hl
      have hm : k ∈ live := Finset.mem_filter.mpr ⟨hk,by omega⟩
      exact hn (seen ⟨k,hm⟩ f hl)
    apply Finset.card_le_card_of_injOn key
    · intro f hf; exact C.into _ (Finset.mem_filter.mp hf).1
    · intro f hf g hg he
      obtain ⟨hf,hnf⟩ := Finset.mem_filter.mp hf
      obtain ⟨hg,hng⟩ := Finset.mem_filter.mp hg
      let k := key f
      let a : pool k := ⟨f,Finset.mem_filter.mpr ⟨hf,rfl⟩⟩
      let b : pool k := ⟨g,Finset.mem_filter.mpr ⟨hg,he.symm⟩⟩
      let r := (pool k).equivFin
      have hk : k ∈ bins := C.into _ hf
      have ha : (pool k).card / 2 * 2 ≤ (r a).val := invisible k hk a hnf
      have hb : (pool k).card / 2 * 2 ≤ (r b).val := invisible k hk b hng
      have hab : r a = r b := Fin.ext (by have := (r a).isLt; have := (r b).isLt; omega)
      exact congrArg Subtype.val (r.injective hab)

variable {A : Scheme V} {raw : A.Idx → Fan V} {parts : Finset (Finset V)}

/-- Consecutive fans, including across the wrap, have compatible endpoint labels. -/
theorem layout_joins (C : Colored P label key bins h) (L : Layout P key bins h A raw)
    (he : ∀ f ∈ P, (label f.a ∈ parts ∧ f.a ∈ label f.a) ∧ (label f.b ∈ parts ∧ f.b ∈ label f.b))
    (i : A.Idx) : ∃ K ∈ parts, (A.body i).b ∈ K ∧ (A.body (A.nxt i)).a ∈ K := by
  have same : kind label (raw i) = kind label (raw (A.nxt i)) :=
    (C.typed _).symm.trans ((congrArg Prod.fst (L.batch i (A.nxt i) rfl)).trans (C.typed _))
  have ha : label (raw i).a = label (raw (A.nxt i)).a := congrArg Prod.fst same
  have hb : label (raw i).b = label (raw (A.nxt i)).b := congrArg Prod.snd same
  have hi := he _ (L.mem i)
  have hj := he _ (L.mem (A.nxt i))
  rw [L.body,L.body]
  by_cases par : i.2.val % 2 = 0
  · have hjp : (A.nxt i).2.val % 2 ≠ 0 := fun e => (nxt_even i (L.even _) |>.mp e) par
    exact ⟨label (raw i).b,hi.2.1,by simpa [orient,par] using hi.2.2,
      by simpa [orient,hjp,reverseFan,hb] using hj.2.2⟩
  · have hjp := (nxt_even i (L.even _)).mpr par
    exact ⟨label (raw i).a,hi.1.1,by simpa [orient,par,reverseFan] using hi.1.2,
      by simpa [orient,hjp,ha] using hj.1.2⟩

end
end Weighted184.Batches
