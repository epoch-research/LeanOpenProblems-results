import Submission.HeavyTagPeak713
import Submission.HTTrain713

/-! The combinatorial allocation in a recurrent mask. `Ticket` records which room in
which a physical label is put, prior to choosing actual matrix entries. Only the
indicated prefix of each book is stored on the root side. -/
namespace HTMaskLift713
open HeavyTag713 Route713.NonFano

inductive Home where
  | large (p : Point) | small (l : Line)
  | port (f : Flag) | double (f : Flag) | single (f : Flag) (d : Bool)
  deriving DecidableEq

def bookHome : Mark → Home
  | .center (.inl p) => .large p
  | .center (.inr l) => .small l
  | .witness (.pt f) _ => .double f
  | .witness (.ln f) d => .single f d

def portHome : Port → Home
  | .pt f => .port f
  | .ln f => .small f.1.2

inductive Room (k : ℕ) where
  | main (s : Home) | helper (m : Mark)
  | loneU (m : Mark) (i : Fin k) | loneV (m : Mark) (i : Fin k)
  deriving DecidableEq

/-- Row palettes are enumerations of neighbors of one of the two distinguished columns.
The common column palette enumerates neighbors of the distinguished row. -/
inductive Palette where | row (d : Bool) | col
  deriving DecidableEq

def Home.palette : Home → Palette
  | .small _ | .double _ => .col
  | _ => .row false

def otherPalette : Mark → Palette
  | .center (.inr _) => .row false
  | .witness (.pt _) d => .row d
  | _ => .col

def Room.palette {k} : Room k → Palette
  | .main s => s.palette
  | .helper m | .loneU m _ => otherPalette m
  | .loneV m _ => (bookHome m).palette

def Palette.cap (u v : ℕ) : Palette → ℕ
  | .row _ => u | .col => v

/-- `cut` is the number of pages with their v-vertex in the root's patch. -/
def cut (k u v : ℕ) (m : Mark) : ℕ := k + 1 - (otherPalette m).cap u v

/-- The local port numbers on each fixed small line are distinct and at most 2. -/
def rank (f : Flag) : ℕ := match f.1.1, f.1.2 with
  | .p1, _ => 0
  | .p2, .l12 => 1 | .p2, _ => 0
  | .p3, .l34 => 0 | .p3, _ => 1
  | .p4, _ => 1
  | .d1, _ => 2
  | .d2, .j12 => 1 | .d2, _ => 2
  | .d3, .j13 => 1 | .d3, _ => 2

theorem rank_lt : ∀ f : Flag, rank f < 4 := by decide

theorem rank_inj : ∀ f g : Flag, f.val.2 = g.val.2 → rank f = rank g → f = g := by
  decide

/-- Root/port locations within a main room. -/
inductive Desk (k : ℕ) where
  | port (p : Port) | book (m : Mark) (j : Option (Fin k))

def Desk.home {k} : Desk k → Home
  | .port p => portHome p | .book m _ => bookHome m

def ordinal {k} : Option (Fin k) → ℕ
  | none => 0 | some i => i.val + 1

theorem ordinal_inj {k} : Function.Injective (@ordinal k) := by
  rintro (_ | i) (_ | j) h <;> simp_all [ordinal, Fin.ext_iff]

def bookIndex (m : Mark) (n : ℕ) : ℕ := match m with
  | .witness (.pt _) d => 2*n + d.toNat
  | _ => n

def Desk.index {k} (u : ℕ) : Desk k → ℕ
  | .port (.pt _) => 0
  | .port (.ln f) => (k+1-u)+1 + rank f
  | .book m j => bookIndex m (ordinal j)

def Desk.OK {k} (u v : ℕ) : Desk k → Prop
  | .book m j => ordinal j ≤ cut k u v m
  | _ => True

private theorem twice_bit_inj {n n' : ℕ} {b b' : Bool}
    (eq : 2*n + b.toNat = 2*n' + b'.toNat) : n = n' ∧ b = b' := by
  cases b <;> cases b' <;> simp_all [Bool.toNat] <;> omega

private theorem bookIndex_inj {m m' : Mark} {n n' : ℕ}
    (hh : bookHome m = bookHome m') (he : bookIndex m n = bookIndex m' n') : m = m' ∧ n = n' := by
  rcases m with (p|l) | ⟨(f|f),d⟩ <;> rcases m' with (q|j) | ⟨(g|g),c⟩ <;>
    simp_all [bookHome, bookIndex]
  exact (twice_bit_inj he).symm

private theorem port_book_ne {k u v} (p : Port) (m : Mark) (j : Option (Fin k))
    (hj : ordinal j ≤ cut k u v m) (hh : portHome p = bookHome m) :
    (Desk.port p : Desk k).index u ≠ (Desk.book m j).index u := by
  rcases p with f | f <;> rcases m with (q|l) | ⟨(g|g),d⟩ <;>
    simp_all [portHome, bookHome, bookIndex, Desk.index, cut, otherPalette, Palette.cap]
  omega

theorem desk_inj {k u v} {d d' : Desk k} (h : d.OK u v) (h' : d'.OK u v)
    (hh : d.home = d'.home) (hi : d.index u = d'.index u) : d = d' := by
  rcases d with p|⟨m,j⟩ <;> rcases d' with p'|⟨m',j'⟩
  · rcases p with f|f <;> rcases p' with g|g <;>
      simp_all [Desk.home,portHome,Desk.index]
    exact rank_inj f g hh hi
  · exact (port_book_ne p m' j' h' hh hi).elim
  · exact (port_book_ne p' m j h hh.symm hi.symm).elim
  · obtain ⟨rfl, eq⟩ := bookIndex_inj hh hi
    rw [ordinal_inj eq]

/-- Tickets distinguish private page rooms from the common helper room. -/
inductive Ticket (k : ℕ) where
  | home (d : Desk k) | help (m : Mark) (j : Option (Fin k))
  | loneU (m : Mark) (i : Fin k) | loneV (m : Mark) (i : Fin k)

def ticket {k} (u v : ℕ) : Lab k → Ticket k
  | .port p => .home (.port p)
  | .tag m .root => .home (.book m none)
  | .tag m .helper => .help m none
  | .tag m (.u i) => if i.val < cut k u v m then .loneU m i else .help m (some i)
  | .tag m (.v i) => if i.val < cut k u v m then .home (.book m (some i)) else .loneV m i

def readTicket {k} : Ticket k → Lab k
  | .home (.port p) => .port p
  | .home (.book m none) => .tag m .root
  | .home (.book m (some i)) | .loneV m i => .tag m (.v i)
  | .help m none => .tag m .helper
  | .help m (some i) | .loneU m i => .tag m (.u i)

theorem ticket_inj {k u v} : Function.Injective (@ticket k u v) := by
  apply Function.LeftInverse.injective (g := readTicket)
  rintro (⟨m,(_|_|i|i)⟩|p) <;> first | rfl | by_cases h : i.val < cut k u v m <;> simp [ticket,h,readTicket]

def Ticket.room {k} : Ticket k → Room k
  | .home d => .main d.home | .help m _ => .helper m
  | .loneU m i => .loneU m i | .loneV m i => .loneV m i

def helpIndex {k} (u v : ℕ) (m : Mark) : Option (Fin k) → ℕ
  | none => 0 | some i => (i.val - cut k u v m) + 1

def Ticket.index {k} (u v : ℕ) : Ticket k → ℕ
  | .home d => d.index u
  | .help m j => helpIndex u v m j
  | .loneU _ _ => 0 | .loneV m _ => bookIndex m 0

def Ticket.OK {k} (u v : ℕ) : Ticket k → Prop
  | .home d => d.OK u v
  | .help m (some i) => cut k u v m ≤ i.val
  | _ => True

theorem ticket_ok {k} (u v : ℕ) (z : Lab k) : (ticket u v z).OK u v := by
  rcases z with ⟨m,(_|_|i|i)⟩ | p <;> first
    | exact True.intro
    | exact Nat.zero_le _
    | by_cases h : i.val < cut k u v m <;> simp [ticket,h,Ticket.OK, Desk.OK, ordinal] <;> omega

theorem slot_inj {k u v} {t t' : Ticket k} (ht : t.OK u v) (ht' : t'.OK u v)
    (hr : t.room = t'.room) (hi : t.index u v = t'.index u v) : t = t' := by
  rcases t with d | ⟨m,j⟩ | ⟨m,i⟩ | ⟨m,i⟩ <;> rcases t' with e | ⟨m',j'⟩ | ⟨m',i'⟩ | ⟨m',i'⟩ <;>
    simp_all [Ticket.room, Ticket.index]
  · exact desk_inj ht ht' hr hi
  · subst m'
    cases j <;> cases j' <;> simp_all [helpIndex,Ticket.OK,Fin.ext_iff]; omega

structure Capacity (k u v : ℕ) : Prop where
  thick : 8 ≤ v
  sorted : v ≤ u
  enough : 2*(k+2) ≤ 2*u+v

private theorem desk_fits {k u v} (c : Capacity k u v) (d : Desk k) (h : d.OK u v) :
    d.index u < d.home.palette.cap u v := by
  obtain ⟨hv, hu, hk⟩ := c
  rcases d with (f|f) | ⟨((p|l)|⟨(f|f),b⟩),j⟩ <;>
    simp_all [Desk.index,Desk.home,Desk.OK,bookHome,portHome,bookIndex,Home.palette,Palette.cap,
      cut,otherPalette]
  all_goals first | have := rank_lt f; omega | cases b <;> simp [Bool.toNat] <;> omega | omega

theorem ticket_fits {k u v} (c : Capacity k u v) (t : Ticket k) (h : t.OK u v) :
    t.index u v < t.room.palette.cap u v := by
  cases t with
  | home d => exact desk_fits c d h
  | _ =>
    obtain ⟨hv, hu, hk⟩ := c
    rename_i m z
    rcases m with (p|l) | ⟨(f|f),b⟩ <;>
      simp_all [Ticket.index,Ticket.room,Room.palette,bookHome,Home.palette,Palette.cap,
        otherPalette,bookIndex]
    all_goals first
      | cases z <;> simp [helpIndex, cut, otherPalette, Palette.cap] <;> omega
      | cases b <;> simp [Bool.toNat] <;> omega
      | omega

end HTMaskLift713
