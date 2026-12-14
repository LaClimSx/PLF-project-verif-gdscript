From Stdlib Require Import String List.
Import ListNotations.
Require Import Valuation GDS_Inductive GDS_Solving GDS_Examples.
Open Scope list_scope.
Open Scope string_scope.
Open Scope gds_scope.

(*  Longer examples: whole programs with 3 or 4 classes, modelled on what a
    small Godot game could contain. Each one runs the program for a few
    frames and checks the final values of some class variables.
    They take longer to check than the examples of GDS_Examples.v (from a
    few seconds to about 1.5 minutes each). 
*)


(* Example 1: enemy and player classes, with a HUD                              
 ---------------------------------------------*)


(* Class 0: the enemy attacks every frame, for 7 damage *)
Definition enemy : topLvl := <[
  var "attacks" := 0 ;
  signal "attack" (("damage", TNat)) ;
  process do
    "attacks" := "attacks" + 1 ;
    emit "attack" (7)
  end
]>.

(* Class 1: the player takes the damage of each attack. It tells the HUD
   its new health, and signals its death when its health reaches 0 *)
Definition player : topLvl := <[
  var "health" := 20 ;
  var "alive" := true ;
  signal "health_changed" (("hp", TNat)) ;
  signal "died" () ;
  ready do bind "take_damage" to "attack" on 0 end ;
  func "take_damage" (("damage", TNat)) do
    "health" := "health" - "damage" ;
    emit "health_changed" ("health") ;
    if "health" == 0 then "alive" := false ; emit "died" () else pass end
  end
]>.

(* Class 2: the HUD shows the player's health (method bound to a signal),
   and its ready waits for the player's death (await) *)
Definition hud : topLvl := <[
  var "shown_hp" := 20 ;
  var "updates" := 0 ;
  var "game_over" := false ;
  ready do
    bind "on_health_changed" to "health_changed" on 1 ;
    await "died" on 1 ;
    "game_over" := true
  end ;
  func "on_health_changed" (("hp", TNat)) do
    "shown_hp" := "hp" ;
    "updates" := "updates" + 1
  end
]>.

(* Health: 20 -> 13 -> 6 -> 0 (subtraction on nat stops at 0). The third
   attack kills the player: "died" wakes the ready of the HUD. *)
Example enemy_player_hud : exists w,
  eval_program 3 [enemy; player; hud] w
  /\ global_of w 1 "health" = Some (Nat 0)
  /\ global_of w 1 "alive" = Some (Bool false)
  /\ global_of w 2 "shown_hp" = Some (Nat 0)
  /\ global_of w 2 "updates" = Some (Nat 3)
  /\ global_of w 2 "game_over" = Some (Bool true).
Proof. eexists. split; [program_run | repeat split; reflexivity]. Qed.


(* Example 2: 4 classes: a timer, a spawner, a collector and a label to show the score
 ----------------------------------------------------------------------*)

(* Class 0: a timer that times out every "wait_time" frames *)
Definition timer : topLvl := <[
  var "ticks" := 0 ;
  var "wait_time" := 2 ;
  signal "timeout" () ;
  process do
    "ticks" := "ticks" + 1 ;
    if "ticks" == "wait_time" then "ticks" := 0 ; emit "timeout" () else pass end
  end
]>.

(* Class 1: spawns a coin at each timeout, in a loop that awaits the timer
   (a coroutine, as with "await $Timer.timeout" in Godot) *)
Definition spawner : topLvl := <[
  var "next_id" := 0 ;
  var "coins_alive" := 0 ;
  signal "coin_spawned" (("id", TNat)) ;
  ready do
    while true do
      await "timeout" on 0 ;
      "next_id" := "next_id" + 1 ;
      "coins_alive" := "coins_alive" + 1 ;
      emit "coin_spawned" ("next_id")
    end
  end
]>.

(* Class 2: collects each new coin. The points of a coin are computed by a
   method with a return value: 10 for an even id, 1 for an odd id *)
Definition collector : topLvl := <[
  var "score" := 0 ;
  signal "score_changed" (("score", TNat)) ;
  ready do bind "collect" to "coin_spawned" on 1 end ;
  func "points_for" (("id", TNat)) -> ("pts", TNat) do
    var "pts" := 1 ;
    if ("id" mod 2) == 0 then "pts" := 10 else pass end
  end ;
  func "collect" (("id", TNat)) do
    var "gained" <- "points_for" ("id") ;
    "score" := "score" + "gained" ;
    emit "score_changed" ("score")
  end
]>.

(* Class 3: a label showing the score *)
Definition score_label : topLvl := <[
  var "text" := 0 ;
  ready do bind "on_score_changed" to "score_changed" on 2 end ;
  func "on_score_changed" (("score", TNat)) do "text" := "score" end
]>.

(* Timeouts at frames 2 and 4: coins 1 (1 point) and 2 (10 points). Each
   timeout goes through four classes: timer -> spawner -> collector ->
   label. *)
Example coins : exists w,
  eval_program 4 [timer; spawner; collector; score_label] w
  /\ global_of w 1 "coins_alive" = Some (Nat 2)
  /\ global_of w 2 "score" = Some (Nat 11)
  /\ global_of w 3 "text" = Some (Nat 11).
Proof. eexists. split; [program_run | repeat split; reflexivity]. Qed.


(* Example 3: a door opened by two pressure plates, in order            
 ----------------------------------------------------------------------*)

(* Class 0: the door waits for plate A, then for plate B. Its process
   counts the frames. *)
Definition door : topLvl := <[
  var "frame" := 0 ;
  var "is_open" := false ;
  var "opened_at" := 0 ;
  ready do
    await "pressed" on 1 ;
    await "pressed" on 2 ;
    "is_open" := true ;
    "opened_at" := "frame"
  end ;
  process do "frame" := "frame" + 1 end
]>.

(* Class 1: plate A is pressed at frame 2 *)
Definition plate_a : topLvl := <[
  var "t" := 0 ;
  signal "pressed" () ;
  process do
    "t" := "t" + 1 ;
    if "t" == 2 then emit "pressed" () else pass end
  end
]>.

(* Class 2: plate B is pressed at frames 1 and 3 *)
Definition plate_b : topLvl := <[
  var "t" := 0 ;
  var "presses" := 0 ;
  signal "pressed" () ;
  process do
    "t" := "t" + 1 ;
    if ("t" mod 2) == 1 then "presses" := "presses" + 1 ; emit "pressed" () else pass end
  end
]>.

(* At frame 1, the door still waits for plate A: nobody waits for plate B,
   and its first press is lost. Plate A wakes the door at frame 2, and the
   second press of plate B opens it at frame 3. *)
Example door_plates : exists w,
  eval_program 3 [door; plate_a; plate_b] w
  /\ global_of w 2 "presses" = Some (Nat 2)
  /\ global_of w 0 "is_open" = Some (Bool true)
  /\ global_of w 0 "opened_at" = Some (Nat 3).
Proof. eexists. split; [program_run | repeat split; reflexivity]. Qed.


(* The three programs are well typed, so they never get stuck, for any
   number of frames (see GDS_Type_Examples.v)                            *)
(*----------------------------------------------------------------------*)

Require Import GDS_Type_System GDS_Type_Solving GDS_Type_Examples.

Example enemy_player_hud_typed : prog_ok ([enemy; player; hud]).
Proof. prog_ok_run. Qed.

Example coins_typed : prog_ok ([timer; spawner; collector; score_label]).
Proof. prog_ok_run. Qed.

Example door_plates_typed : prog_ok ([door; plate_a; plate_b]).
Proof. prog_ok_run. Qed.

Example coins_never_stuck : forall n, ~ gets_stuck n ([timer; spawner; collector; score_label]).
Proof. intro n. apply well_typed_not_stuck. exact coins_typed. Qed.
