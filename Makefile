.PHONY: rocq clean

ROCQC=rocq compile

rocq:
	$(ROCQC) Valuation.v
	$(ROCQC) GDS_Inductive.v
	$(ROCQC) GDS_Solving.v
	$(ROCQC) GDS_Examples.v
	$(ROCQC) GDS_Type_System.v
	$(ROCQC) GDS_Type_Soundness.v



clean:
	rm -f *.vo* *.glob *.aux .*.aux .*.cache
