/* Plugin interface for the C generator snarkhunter 2.0b. */
#define FILTER audit_graph
#define SUMMARY audit_summary
extern int audit_graph(const unsigned char (*rows)[4], int n);
extern void audit_summary(void);
