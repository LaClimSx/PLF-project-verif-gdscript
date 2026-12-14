.PHONY: rocq long clean

ROCQC=rocq compile

rocq:
	$(ROCQC) Valuation.v
	$(ROCQC) GDS_Inductive.v
	$(ROCQC) GDS_Solving.v
	$(ROCQC) GDS_Examples.v
	$(ROCQC) GDS_Type_System.v
	$(ROCQC) GDS_Type_Soundness.v
	$(ROCQC) GDS_Type_Solving.v
	$(ROCQC) GDS_Type_Examples.v

# Longer examples (a few minutes): run after make rocq
long:
	$(ROCQC) GDS_Examples_Long.v



clean:
	rm -f *.vo* *.glob *.aux .*.aux .*.cache
